import Steps.CurveAperture
import Steps.BoxDerivative

/-! Curvature is used only for the final quadratic graph. Otherwise fourth powers suffice. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma wide_curvature (s : Wide m N B) (hb : B^2*Q^2 ≤ b) {t : ℕ}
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

def wide_radius (m N P b z : ℕ) := N^14*z*b/(m*P^2)

lemma wide_tangent (h : Points m N a b S t x) (g : Tier m N P S t x)
    (s : Wide m N B) (hh : Height m N B a b)
    (hp : 0 < P) (hb : B^2*Q^2 ≤ b) (hw : Inside S x X (span P Q N))
    (hi : i ∈ S) (hj : j ∈ S) :
    (drift (x j) (t j) (x i) (t i)).natAbs ≤ wide_radius m N P b (x j) := by
  have hm := s.start.trans_le s.length
  have hx : m^2*P^2 ≤ x i^2*N^2 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left (g _ hi).2.1.le 2
  have hgap : ((x i:ℤ)-x j).natAbs ≤ span P Q N := by
    have := hw _ hi
    have := hw _ hj
    omega
  have he := (drift_norm (h _ hi).2.2.2 (h _ hj).2.2.2 (h _ hi).1 (h _ hj).1
    hgap (g _ hi).2.2 (g _ hj).2.2).trans
    (wide_curvature s hb (s.bounds h hh g hj).1 (g _ hj).2.1)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < m*P^2)).mpr
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = (drift (x j) (t j) (x i) (t i)).natAbs*(m^2*P^2) := by ring
    _ ≤ (drift (x j) (t j) (x i) (t i)).natAbs*(x i^2*N^2) := Nat.mul_le_mul_left _ hx
    _ = (drift (x j) (t j) (x i) (t i)).natAbs*x i^2*N^2 := by ring
    _ ≤ N^12*x j*b*m*N^2 := Nat.mul_le_mul_right _ he
    _ = _ := by ring

lemma wide_tilt (h : Points m N a b S t x) (g : Tier m N P S t x)
    (s : Wide m N B) (hh : Height m N B a b)
    (hp : 0 < P) (hb : B^2*Q^2 ≤ b) (hw : Inside S x X (span P Q N))
    (hj : j ∈ S) (i : ℕ) (hi : i ∈ S) :
    |(x j:ℤ)*(t i-t j:ℤ)+2*t j*(x i-X:ℤ)+2*t j*(X-x j:ℤ)| ≤
      (wide_radius m N P b (x j):ℤ) := by
  have he := wide_tangent h g s hh hp hb hw hi hj
  rw [show (x j:ℤ)*(t i-t j:ℤ)+2*t j*(x i-X:ℤ)+2*t j*(X-x j:ℤ) =
    drift (x j) (t j) (x i) (t i) by unfold drift;ring]
  rw [← Int.natCast_natAbs]
  exact_mod_cast he

lemma wide_third (s : Wide m N B) (hl : P ≤ B) (hd : m*P < N^40*b) (hq : 0 < Q) :
    span P Q N^3 < b*Q^3 := by
  refine Nat.lt_of_mul_lt_mul_left (a:=N^40) ?_
  unfold span
  calc
    _ = N^55*P^2*(P*Q^3) := by ring
    _ ≤ m*(P*Q^3) := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hl _)).trans (s.limit (by decide) le_rfl).le)
    _ = m*P*Q^3 := by ring
    _ < N^40*b*Q^3 := Nat.mul_lt_mul_of_pos_right hd (by positivity)
    _ = _ := by ring

lemma easy_fourth (s : Wide m N B) (h : Aperture m N P Q) (hl : P ≤ B)
    (hd : m*P < N^40*b) (hw : b < B^2*Q^2) :
    span P Q N^4 < b*Q^4 := by
  have hm := s.positive
  have hq := s.start.trans_le h.low
  have h₁ : N^20*P ≤ Q^2 := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ = N^20*(m*P) := by ring
      _ ≤ N^20*(N^40*(B^2*Q^2)) := Nat.mul_le_mul_left _
        (hd.le.trans (Nat.mul_le_mul_left _ hw.le))
      _ = N^60*B^2*Q^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (s.limit (by decide) (by decide)).le
  have h₂ : N^60*P^3 ≤ m := by
    have := Nat.pow_le_pow_left h₁ 3
    rw [mul_pow,← pow_mul,← pow_mul] at this
    exact this.trans (h.small s hl)
  refine Nat.lt_of_mul_lt_mul_left (a:=N^40) ?_
  unfold span
  calc
    _ = N^60*P^3*(P*Q^4) := by ring
    _ ≤ m*(P*Q^4) := Nat.mul_le_mul_right _ h₂
    _ = m*P*Q^4 := by ring
    _ < N^40*b*Q^4 := Nat.mul_lt_mul_of_pos_right hd (by positivity)
    _ = _ := by ring

lemma depth_price (s : Wide m N B) (h : Aperture m N P Q) (hl : P ≤ B) (hp : 0 < P)
    (hb : 0 < b) (hz : 0 < z) :
    3*wide_radius m N P b z*span P Q N^4 < b*z*(Q^2)^2 := by
  have hq := s.start.trans_le h.low
  have h₁ : 3 ≤ N := le_trans (by decide) s.big
  refine Nat.lt_of_mul_lt_mul_right (a:=m*P^2) ?_
  have hv : wide_radius m N P b z*(m*P^2) ≤ N^14*z*b := Nat.div_mul_le_self _ _
  calc
    _ = 3*(wide_radius m N P b z*(m*P^2))*span P Q N^4 := by ring
    _ ≤ N*(N^14*z*b)*span P Q N^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ hv)
    _ = N^35*P^2*(P^2*b*z*Q^4) := by unfold span; ring
    _ < m*(P^2*b*z*Q^4) := Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)).trans_lt (s.limit (by decide) le_rfl))
      (by positivity)
    _ = _ := by ring

end

end Steps.Curve
