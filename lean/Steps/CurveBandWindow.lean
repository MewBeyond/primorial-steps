import Steps.CurveFineCost
import Steps.CurveAngled
import Steps.CurveShiftEight
import Steps.CurveBandDrift

/-! Raw and translated ordinate bounds on each nonempty horizontal window. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma band_grid (s : Broad m N B) (hh : Height m N B a b) (hc : a.Coprime b)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hp : 0 < P) (hw : Inside S x X (span P Q N)) :
    Grid S x t a b X 0 (span P Q N) (m*B^2/P^2) (m^4) := by
  refine h.grid hc s.unit.square (s.long.trans (Nat.le_self_pow (by decide) _))
    (s.height hh) hw (Nat.zero_le _) (fun i hi => ⟨?_,Nat.zero_le _⟩)
  rw [zero_add]
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos hp)).mpr (s.bounds h hh g hi).1

lemma band_width (s : Broad m N B) (hh : Height m N B a b)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hp : 0 < P) (hw : Inside S x X (span P Q N)) (hj : j ∈ S) (i : ℕ) (hi : i ∈ S) :
    t i ≤ t j+breadth m N P B b Q ∧ t j ≤ t i+breadth m N P B b Q := by
  have hz : Inside S x X (P*N^2*(Q*N^3)) := by
    rw [show P*N^2*(Q*N^3)=span P Q N by unfold span;ring]
    exact hw
  exact ⟨g.core_spread h s.start s.positive hh hp hz hi hj,
    g.core_spread h s.start s.positive hh hp hz hj hi⟩

lemma peak_window (s : Broad m N B) (hh : Height m N B a b) (he : Equipment L angled N)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hu : m ≤ N^(L+1)) (hQ : Peak m N b Q) (hq : N ≤ Q)
    (hw : Inside S x X (span P Q N)) (hj : j ∈ S) : S.card ≤ 21*(N^4*Q) := by
  have hv := s.step hh
  have hq' := s.start.trans_le hq
  have ht := breadth_bound (P:=P) s.ten le_rfl (hQ.upright s hb)
  have hy : m*B^2/P^2*P^2 ≤ m*B^2 := Nat.div_mul_le_self _ _
  exact eight_grid (band_grid s hh hc h g hp hw) hc (he.ready s.length hu hq) hv hb
    hr.charges (four_options hr hb hv) (T:=t j) (band_width s hh h g hp hw hj)
    (hQ.gap s hq' hl) (angled_center he.factor (cost_upright s hQ.upper hb ht hy))
    (hQ.volume s hl hb hq' ht hy)

end

end Steps.Curve
