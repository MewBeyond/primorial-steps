import Steps.EqualRatio

/-! What a single prime sees in two normalized harmonic sums. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

def cleared (b n : ℕ) := ∑ i ∈ units n, cof b (i-1)

lemma cleared_real {b n : ℕ} (hn : n ≤ b) :
    (cleared b n:ℝ) = (den b:ℝ)*weightSum n n := by
  change (cleared b n:ℝ) = (den b:ℝ)*(∑ i ∈ units n, 1/(i:ℝ))
  rw [cleared,Nat.cast_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨h₁,h₂,_⟩ := mem_units.mp hi
  have he : (i-1+1)*cof b (i-1) = den b :=
    Finset.mul_prod_erase (range b) (fun j => j+1) (mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h₁] at he
  rw [← he,Nat.cast_mul]
  field_simp

lemma cleared_equal {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (h : rate a = rate b) :
    (a*b.totient)*cleared b a = (b*a.totient)*cleared b b := by
  have hb : 0 < b := by omega
  have hs (u : ℕ) : size u u = (u.totient:ℝ) := by rw [size,← units_card];rfl
  have hp : (0:ℝ) < a.totient := by exact_mod_cast Nat.totient_pos.mpr ha
  have hq : (0:ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  rw [← mean_self,← mean_self,mean,mean,hs,hs,div_eq_div_iff hp.ne' hq.ne'] at h
  have he : (a:ℝ)*b.totient*cleared b a = (b:ℝ)*a.totient*cleared b b := by
    rw [cleared_real hab.le,cleared_real (le_refl b)]
    linarith only [congrArg (fun z : ℝ => z*den b) h]
  exact_mod_cast he

lemma cleared_mod {b n p : ℕ} (hp : p.Prime) (hb : p ≤ b) :
    cleared b n ≡ (if p ∈ units n then cof b (p-1) else 0) [MOD p] := by
  have hu := hp.pos
  have he : (∑ i ∈ (units n).erase p, cof b (i-1)) ≡ 0 [MOD p] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    apply dvd_sum
    intro i hi
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    have := (mem_units.mp hm).1
    exact cof_other hu hb (by omega)
  unfold cleared
  split
  next h =>
    have ht := he.add_right (cof b (p-1))
    rw [Finset.sum_erase_add _ (fun i => cof b (i-1)) h,zero_add] at ht
    exact ht
  next h => rwa [erase_eq_of_notMem h] at he

lemma upper_prime_unit {p n : ℕ} (hp : p.Prime) (h₁ : p < n) (h₂ : n < 2*p) :
    p ∈ units n := by
  refine mem_units.mpr ⟨hp.pos,h₁.le,hp.coprime_iff_not_dvd.mpr ?_⟩
  intro h
  have := Nat.eq_of_dvd_of_lt_two_mul (by omega : n ≠ 0) h h₂
  omega

theorem rate_mod {a b p : ℕ} (ha : 0 < a) (hab : a < b) (h : rate a = rate b)
    (hp : p.Prime) (h₁ : p < b) (h₂ : b < 2*p) :
    a*b.totient ≡ b*a.totient [MOD p] := by
  have hb := upper_prime_unit hp h₁ h₂
  have hs := (cleared_mod (n := a) hp h₁.le).mul_left (a*b.totient)
  have ht := (cleared_mod (n := b) hp h₁.le).mul_left (b*a.totient)
  rw [cleared_equal ha hab h] at hs
  rw [if_pos hb] at ht
  have hu := hs.symm.trans ht
  by_cases hm : p ∈ units a
  · rw [if_pos hm] at hu
    exact Nat.ModEq.cancel_right_of_coprime (cof_unit hp h₂).gcd_eq_one hu
  rw [if_neg hm,mul_zero] at hu
  have hd := Nat.modEq_zero_iff_dvd.mp hu.symm
  have hv := (cof_unit hp h₂).dvd_of_dvd_mul_right hd
  have hh := ((mem_units.mp hb).2.2).dvd_of_dvd_mul_left hv
  have hl := Nat.le_of_dvd (Nat.totient_pos.mpr ha) hh
  have he := hp.two_le
  have hw := Nat.totient_le a
  have hg := Nat.totient_lt a (by omega)
  exact (hm (upper_prime_unit hp (by omega) (by omega))).elim

end Steps.Slope
