import Steps.BoxInterpolate
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Int.Basic

/-! At most n residue classes per prime. The auxiliary denominator need not be a unit. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u : ι → ℤ} {f : ℕ → ℤ}
  {a D z : ℤ} {b p n : ℕ}

def level (b n p : ℕ) := (b.factorization p-1)/n

def residue (b n p : ℕ) (x : ℤ) := x % (p:ℤ)^(level b n p+1)

lemma level_span (hn : 0 < n) (hp : p ∈ b.primeFactors) :
    level b n p*n < b.factorization p ∧ b.factorization p ≤ (level b n p+1)*n := by
  obtain ⟨hp,hd,hb⟩ := Nat.mem_primeFactors.mp hp
  have hh := hp.factorization_pos_of_dvd hb hd
  have hl := Nat.div_mul_le_self (b.factorization p-1) n
  have hu := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self ((b.factorization p-1)/n))
  rw [Nat.succ_eq_add_one] at hu
  unfold level
  generalize b.factorization p = e at *
  omega

lemma obstruction {r : ℕ} (hc : IsCoprime (b:ℤ) a) (hd : D ≠ 0)
    (hp : Prime (p:ℤ)) (he : p^(r+1) ∣ b) :
    ¬Local p (D*b) ((p:ℤ)^r*(1*(-D*a))) := by
  rintro ⟨v,hv,h⟩
  have hh : D*(b:ℤ) ∣ D*(-(v*(p:ℤ)^r)*a) := h.trans (dvd_of_eq (by ring))
  have hb := hc.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left hd).mp hh)
  have ht : (p:ℤ)^(r+1) ∣ v*(p:ℤ)^r :=
    (show (p:ℤ)^(r+1) ∣ (b:ℤ) by exact_mod_cast he).trans (dvd_neg.mp hb)
  rw [pow_succ'] at ht
  exact hv ((mul_dvd_mul_iff_right (pow_ne_zero _ hp.ne_zero)).mp ht)

theorem residue_count (hn : 0 < n) (hc : IsCoprime (b:ℤ) a) (hd : D ≠ 0)
    (hz : valAt (n+1) f z = -D*a)
    (h : ∀ i ∈ S, D*(b:ℤ) ∣ valAt (n+1) f (u i)) (hp : p ∈ b.primeFactors) :
    (S.image (residue b n p ∘ u)).card ≤ n := by
  by_contra! he
  let R := S.image (residue b n p ∘ u)
  have aux (w : ℤ) : ∃ v : ℤ, w ∈ R → residue b n p v = w ∧ D*(b:ℤ) ∣ valAt (n+1) f v := by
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
  have ht := interpolate (D:=D*(b:ℤ)) (f:=f) (c:=1) hpi he hsep
    (fun i hi => Local.of_dvd hpi (by rw [one_mul];exact (hv _ hi).2)) z
  rw [hz] at ht
  exact obstruction hc hd hpi ((hpr.pow_dvd_iff_le_factorization
    (Nat.mem_primeFactors.mp hp).2.2).mpr (level_span hn hp).1) ht


end

end Steps.Box
