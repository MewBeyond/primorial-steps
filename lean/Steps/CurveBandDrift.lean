import Steps.CurveBand
import Steps.BoxDerivative

/-! Distance from the rational tangent on a widened horizontal interval. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma curvature (s : Broad m N B) (hb : B^2*Q^2 ≤ b) {t : ℕ}
    (ht : t*P^2 ≤ m*B^2) (hz : m*P < z*N) :
    z*b*m+t*(span P Q N)^2*(3*m*P) ≤ N^12*z*b*m := by
  have hn : 4 ≤ N := le_trans (by decide) s.ten
  have hv := Nat.le_mul_of_pos_left (z*b*m) (Nat.pow_pos s.start : 0 < N^11)
  have hh : t*P^2*Q^2 ≤ m*b :=
    (Nat.mul_le_mul_right _ ht).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hb)
  calc
    _ = z*b*m+3*N^10*(t*P^2*Q^2)*(m*P) := by unfold span;ring
    _ ≤ N^11*(z*b*m)+3*N^10*(m*b)*(z*N) := Nat.add_le_add hv (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hh) hz.le)
    _ = 4*(N^11*z*b*m) := by ring
    _ ≤ N*(N^11*z*b*m) := Nat.mul_le_mul_right _ hn
    _ = _ := by ring

def radius (m N P b z : ℕ) := N^14*z*b/(m*P^2)

lemma tangent_band (h : Points m N a b S t x) (g : Tier m N P S t x)
    (s : Broad m N B) (hh : Height m N B a b)
    (hp : 0 < P) (hb : B^2*Q^2 ≤ b) (hw : Inside S x X (span P Q N))
    (hi : i ∈ S) (hj : j ∈ S) :
    (drift (x j) (t j) (x i) (t i)).natAbs ≤ radius m N P b (x j) := by
  have hm := s.start.trans_le s.length
  have hx : m^2*P^2 ≤ x i^2*N^2 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left (g _ hi).2.1.le 2
  have hgap : ((x i:ℤ)-x j).natAbs ≤ span P Q N := by
    have := hw _ hi
    have := hw _ hj
    omega
  have he := (drift_norm (h _ hi).2.2.2 (h _ hj).2.2.2 (h _ hi).1 (h _ hj).1
    hgap (g _ hi).2.2 (g _ hj).2.2).trans
    (curvature s hb (s.bounds h hh g hj).1 (g _ hj).2.1)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < m*P^2)).mpr
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = (drift (x j) (t j) (x i) (t i)).natAbs*(m^2*P^2) := by ring
    _ ≤ (drift (x j) (t j) (x i) (t i)).natAbs*(x i^2*N^2) := Nat.mul_le_mul_left _ hx
    _ = (drift (x j) (t j) (x i) (t i)).natAbs*x i^2*N^2 := by ring
    _ ≤ N^12*x j*b*m*N^2 := Nat.mul_le_mul_right _ he
    _ = _ := by ring

lemma tilted_band (h : Points m N a b S t x) (g : Tier m N P S t x)
    (s : Broad m N B) (hh : Height m N B a b)
    (hp : 0 < P) (hb : B^2*Q^2 ≤ b) (hw : Inside S x X (span P Q N))
    (hj : j ∈ S) (i : ℕ) (hi : i ∈ S) :
    |(x j:ℤ)*(t i-t j:ℤ)+2*t j*(x i-X:ℤ)+2*t j*(X-x j:ℤ)| ≤
      (radius m N P b (x j):ℤ) := by
  have he := tangent_band h g s hh hp hb hw hi hj
  rw [show (x j:ℤ)*(t i-t j:ℤ)+2*t j*(x i-X:ℤ)+2*t j*(X-x j:ℤ) =
    drift (x j) (t j) (x i) (t i) by unfold drift;ring]
  rw [← Int.natCast_natAbs]
  exact_mod_cast he

end

end Steps.Curve
