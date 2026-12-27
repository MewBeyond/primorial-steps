import Steps.CurveWideFine
import Steps.CurveExactCost

/-! At high steps use both block orders on the same window with the same parameter choice. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 60000

lemma wide_grid (s : Wide m N B) (hh : Height m N B a b) (hc : a.Coprime b)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hp : 0 < P) (hw : Inside S x X (span P Q N)) :
    Grid S x t a b X 0 (span P Q N) (m*B^2/P^2) (m^4) := by
  refine h.grid hc s.unit.square (s.long.trans (Nat.le_self_pow (by decide) _))
    (s.height hh) hw (Nat.zero_le _) (fun i hi => ⟨?_,Nat.zero_le _⟩)
  rw [zero_add]
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos hp)).mpr (s.bounds h hh g hi).1

theorem wide_window (s : Wide m N B) (hh : Height m N B a b)
    (he : Equipment L balanced N) (hQ : Aperture m N P Q)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hu : m ≤ N^(L+1)) (hd : m*P < N^40*b)
    (hw : Inside S x X (span P Q N)) (hj : j ∈ S) :
    S.card ≤ 21*(N^4*Q) := by
  have ht := s.step hh
  have hx := wide_grid s hh hc h g hp hw
  have hm := (g _ hj).2.1.trans_le (Nat.mul_le_mul_right _ (hw _ hj).2)
  obtain ⟨hX,hv⟩ := origin (b:=b) s hQ hl hm
  have hw' : m*B^2/P^2*P^2 ≤ m*B^2 := Nat.div_mul_le_self _ _
  have hq := s.start.trans_le hQ.low
  have hi (i) (h' : i ∈ S) : a ≤ x i^2*t i ∧ x i^2*t i ≤ a+m*b := by
    rw [mul_comm,← (h _ h').2.2.2]
    exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (Nat.mul_le_mul_right _ (h _ h').1.le) _⟩
  have h₀ := wide_third s hl hd hq
  have h₁ := balanced_volume he.factor (hQ.coarse s hp hb hX hv hw')
  have h₂ := hQ.fine s hb hX hv hw'
  have h₃ := wide_fine_test s hh hQ hb hp hl h g hd hw hj
  refine exact_grid hx hc (he.ready s.length hu hQ.low) ht (wide_window_small s hl (hQ.small s hl))
    hb hr hX hi h₀ h₃ h₁ ?_
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (le_trans (by decide : Nat.factorial 8 ≤ Nat.factorial 10) s.big)))) h₂

end

end Steps.Curve
