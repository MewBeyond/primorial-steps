import Steps.BoxResidues

/-! Residue labels from the reduced denominator of a leading coefficient. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Steps.Box

section

variable {p D c x y z : ℤ} {r n : ℕ}
variable {ι : Type} {S : Finset ι} {u : ι → ℤ} {f : ℕ → ℤ}

lemma interpolate_top (hp : Prime p) (hh : n < S.card)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬p^(r+1) ∣ u i-u j)
    (hv : ∀ i ∈ S, Local p D (c*valAt (n+1) f (u i))) :
    Local p D (p^(r*n)*(c*f n)) := by
  induction n generalizing S c f with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp hh
    simpa [val_one] using hv i hi
  | succ n ih =>
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_lt_of_lt hh)
    obtain ⟨g,hgn,hg⟩ := quotient_shift n f (u j)
    have hr (i) (hi : i ∈ S.erase j) : Local p D (p^r*c*valAt (n+1) g (u i)) := by
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      rw [mul_assoc]
      apply Local.remove hp (c:=u i-u j) _ (hs _ hi _ hj hne)
      rw [mul_left_comm,hg,mul_sub]
      exact (hv _ hi).sub hp (hv _ hj)
    have ht := ih (S:=S.erase j) (by rw [card_erase_of_mem hj]; omega)
      (fun _ hi _ hk => hs _ (mem_erase.mp hi).2 _ (mem_erase.mp hk).2) hr
    rw [hgn] at ht
    rw [mul_add r n,mul_one,pow_add]
    convert ht using 1
    ring

end

variable {ι : Type} {S : Finset ι} {u : ι → ℤ} {f : ℕ → ℤ}
  {D : ℤ} {b p n : ℕ}

theorem residue_top (hn : 0 < n)
    (kill : ∀ v : ℤ, D ∣ v*f n → (b:ℤ) ∣ v)
    (h : ∀ i ∈ S, D ∣ valAt (n+1) f (u i)) (hp : p ∈ b.primeFactors) :
    (S.image (residue b n p ∘ u)).card ≤ n := by
  by_contra! he
  let R := S.image (residue b n p ∘ u)
  have aux (w : ℤ) : ∃ v : ℤ, w ∈ R → residue b n p v = w ∧ D ∣ valAt (n+1) f v := by
    by_cases hw : w ∈ R
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact ⟨u i,fun _ => ⟨rfl,h _ hi⟩⟩
    exact ⟨0,fun e => (hw e).elim⟩
  choose v hv using aux
  have hsep (i) (hi : i ∈ R) (j) (hj : j ∈ R) (he : i ≠ j) :
      ¬(p:ℤ)^(level b n p+1) ∣ v i-v j := by
    intro hg
    have hr : residue b n p (v j) = residue b n p (v i) := Int.modEq_iff_dvd.mpr hg
    rw [(hv _ hj).1,(hv _ hi).1] at hr
    exact he hr.symm
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpi := Nat.prime_iff_prime_int.mp hpr
  have ht := interpolate_top (D:=D) (f:=f) (c:=1) hpi he hsep
    (fun i hi => Local.of_dvd hpi (by rw [one_mul];exact (hv _ hi).2))
  obtain ⟨v,hv,hd⟩ := ht
  rw [one_mul,← mul_assoc] at hd
  have hg := kill _ hd
  have hk : p^(level b n p*n+1) ∣ b :=
    (hpr.pow_dvd_iff_le_factorization (Nat.mem_primeFactors.mp hp).2.2).mpr (level_span hn hp).1
  have hz : (p:ℤ)^(level b n p*n+1) ∣ v*(p:ℤ)^(level b n p*n) :=
    (show (p:ℤ)^(level b n p*n+1) ∣ (b:ℤ) by exact_mod_cast hk).trans hg
  rw [pow_succ'] at hz
  exact hv ((mul_dvd_mul_iff_right (pow_ne_zero _ hpi.ne_zero)).mp hz)

theorem top_labels (hn : 0 < n) (hb : 0 < b)
    (kill : ∀ v : ℤ, D ∣ v*f n → (b:ℤ) ∣ v)
    (h : ∀ i ∈ S, D ∣ valAt (n+1) f (u i))
    (hu : Set.InjOn u (S : Set ι))
    (hg : ∀ i ∈ S, ∀ j ∈ S, u i ≠ u j → ¬ b ∣ (u i-u j).natAbs^n) :
    S.card ≤ n^b.primeFactors.card := by
  let W := fun p => S.image (residue b n p ∘ u)
  let g (i : ι) : ∀ p ∈ b.primeFactors, ℤ := fun p _ => residue b n p (u i)
  have hm : Set.MapsTo g (↑S) (↑(b.primeFactors.pi W)) := by
    intro i hi
    exact mem_pi.mpr fun p _ => mem_image.mpr ⟨i,hi,rfl⟩
  have hi : Set.InjOn g (↑S) := by
    intro i hi j hj he
    refine hu hi hj ?_
    by_contra hne
    have hv := power_gap (x:=u i) (y:=u j) hn hb (fun p hp => congrFun (congrFun he p) hp)
    exact hg _ hi _ hj hne hv
  refine (card_le_card_of_injOn g hm hi).trans ?_
  rw [card_pi,← prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => residue_top hn kill h hp)



end

end Steps.Curve
