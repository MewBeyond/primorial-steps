import Steps.CubeOrbit

/-! From a positive sum to a progression with small common divisor. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma clear_three {k T x y : ℕ} (ht : 0 < T)
    (hx : Full k (T^k*x)) (hy : Full k (T^k*y)) (hz : Full k (T^k*(x+y)))
    (hc : x.Coprime y) (hne : x ≠ y) :
    ∃ N d : ℕ, 0 < N ∧ 0 < d ∧ (2*T)^k*(x+y) ≤ top 3 N d ∧
      Progression k 3 N d ∧ N.gcd d ≤ 2*(2*T)^k := by
  have aux (a b : ℕ) (ha : Full k (T^k*a)) (hb : Full k (T^k*b))
      (hm : Full k (T^k*(a+b))) (hp : a.Coprime b) (hl : a < b) :
      ∃ N d : ℕ, 0 < N ∧ 0 < d ∧ (2*T)^k*(a+b) ≤ top 3 N d ∧
        Progression k 3 N d ∧ N.gcd d ≤ 2*(2*T)^k := by
    let z := b-a
    have he : a+z=b := by unfold z;omega
    have h₁ : (2*a).gcd z ≤ 2 := by
      let g := (2*a).gcd z
      have hu : g ∣ 2*b := by
        rw [← he,mul_add]
        exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
      have hv := Nat.dvd_gcd (Nat.gcd_dvd_left (2*a) z) hu
      rw [Nat.gcd_mul_left,hp.gcd_eq_one,mul_one] at hv
      exact Nat.le_of_dvd (by decide) hv
    have hpos := Nat.pos_of_mul_pos_left ha.1
    have hz' : 0 < z := by omega
    have hfull (t : ℕ) (hh : Full k (T^k*t)) : Full k ((2*T)^k*(2*t)) := by
      rw [mul_pow,mul_mul_mul_comm,← pow_succ]
      exact full_mul (full_pow_more (by decide) (by omega)) hh
    refine ⟨(2*T)^k*(2*a),(2*T)^k*z,by positivity,by positivity,?_,?_,?_⟩
    · change (2*T)^k*(a+b) ≤ (2*T)^k*(2*a)+2*((2*T)^k*z)
      rw [mul_left_comm 2 ((2*T)^k),← mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · intro i hi
      rw [mul_left_comm i,← mul_add]
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · rw [zero_mul,add_zero]
        exact hfull _ ha
      · rw [one_mul,show 2*a+z=a+b by omega,mul_pow,mul_assoc]
        exact full_mul (full_power (by decide)) hm
      rw [show 2*a+2*z=2*b by omega]
      exact hfull _ hb
    rw [Nat.gcd_mul_left,mul_comm 2 ((2*T)^k)]
    exact Nat.mul_le_mul_left _ h₁
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux _ _ hx hy hz hc h
  rw [add_comm x y] at hz ⊢
  exact aux _ _ hy hx hz hc.symm h

end Steps.Spacing
