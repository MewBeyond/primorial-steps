import Steps.CurveDerivative
import Steps.BoxInterpolate

/-! A leading coefficient which is a unit limits the number of ordinates above one abscissa. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {M : ℤ} {g : ℕ → ℤ → ℤ}
  {x t z v c p : ℤ} {n j e i k : ℕ}

lemma roots_mod {f : ℕ → ℤ} (hp : Prime p) (hc : ¬p ∣ f n)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬p ∣ y i-y j)
    (hv : ∀ i ∈ S, p ∣ valAt (n+1) f (y i)) : S.card ≤ n := by
  induction n generalizing S f with
  | zero =>
    apply le_of_eq
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun i hi => hc (by simpa [val_one] using hv i hi)
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with he|⟨j,hj⟩
    · simp [he]
    obtain ⟨a,ha,he⟩ := quotient_shift n f (y j)
    have hh (i) (hi : i ∈ S.erase j) : p ∣ valAt (n+1) a (y i) := by
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      have hd := dvd_sub (hv i hi) (hv j hj)
      rw [← he] at hd
      exact (hp.dvd_or_dvd hd).resolve_left (hs i hi j hj hne)
    have hu := ih (S:=S.erase j) (by rwa [ha])
      (fun i hi k hk => hs _ (mem_erase.mp hi).2 _ (mem_erase.mp hk).2) hh
    have := card_erase_add_one hj
    omega

lemma roots_image {f : ℕ → ℤ} (hp : Prime p) (hc : ¬p ∣ f n)
    (hv : ∀ i ∈ S, p ∣ valAt (n+1) f (y i)) :
    (S.image fun i => y i % p).card ≤ n := by
  let R := S.image fun i => y i % p
  have hh (x : ℤ) : ∃ z : ℤ, x ∈ R → z%p=x ∧ p ∣ valAt (n+1) f z := by
    by_cases hx : x ∈ R
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ⟨y i,fun _ => ⟨rfl,hv i hi⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose w hw using hh
  refine roots_mod (S:=R) (y:=w) hp hc ?_ (fun i hi => (hw i hi).2)
  intro i hi j hj he hd
  have ht : w j%p=w i%p := Int.modEq_iff_dvd.mpr hd
  exact he (((hw _ hi).1.symm.trans ht.symm).trans (hw _ hj).1)

lemma ordinate_count (hf : Family n g) (hp : Prime p) (hc : ¬p ∣ g n x)
    (h : ∀ i ∈ S, form n g (u i) (y i) = 0)
    (hu : ∀ i ∈ S, u i ≡ x [ZMOD p]) :
    (S.image fun i => y i % p).card ≤ n := by
  refine roots_image (f:=fun j => g j x) hp hc ?_
  intro i hi
  have ht := form_respects hf (hu i hi) (Int.ModEq.refl (y i))
  rw [h i hi] at ht
  exact Int.modEq_zero_iff_dvd.mp ht.symm


end

end Steps.Curve
