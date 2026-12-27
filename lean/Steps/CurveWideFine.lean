import Steps.CurveExactGrid
import Steps.CurveWideTangent

/-! Clear the window origin before taking the size comparison and choose the final local test. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 60000

lemma wide_room (s : Wide m N B) (hq : Q^6 ≤ m) : N^7*Q ≤ m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  calc
    _ = N^42*Q^6 := by ring
    _ ≤ m^5*m := Nat.mul_le_mul (s.save (by decide)).le hq
    _ = _ := by ring

lemma origin (s : Wide m N B) (h : Aperture m N P Q) (hl : P ≤ B)
    (hx : m*P < (X+span P Q N)*N) : 0 < X ∧ (m*b)*m*P^2 ≤ N^4*b*X^2 := by
  have hn : 2 ≤ N := s.base
  have h₀ : span P Q N*N*2 ≤ m*P := by
    calc
      _ ≤ span P Q N*N*N := Nat.mul_le_mul_left _ hn
      _ = N^7*Q*P := by unfold span;ring
      _ ≤ _ := Nat.mul_le_mul_right _ (wide_room s (h.small s hl))
  have h₁ : m*P < N^2*X := by
    rw [add_mul] at hx
    calc
      _ < 2*(X*N) := by omega
      _ ≤ N*(X*N) := Nat.mul_le_mul_right _ hn
      _ = _ := by ring
  refine ⟨Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h₁),?_⟩
  calc
    _ = b*(m*P)^2 := by ring
    _ ≤ b*(N^2*X)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁.le _)
    _ = _ := by ring

lemma wide_window_small (s : Wide m N B) (hl : P ≤ B) (hq : Q^6 ≤ m) :
    span P Q N ≤ m^4 := by
  have hp : P ≤ m := hl.trans (show B ≤ m from by
    simpa using (s.limit (d:=0) (e:=1) (by decide) (by decide)).le)
  have ht := (Nat.le_self_pow (by decide : 6 ≠ 0) Q).trans hq
  unfold span
  exact (Nat.mul_le_mul (Nat.mul_le_mul hp ht)
    (s.save (by decide : 5 < 50000*2)).le).trans_eq (by ring)

lemma wide_fine_test (s : Wide m N B) (hh : Height m N B a b)
    (hQ : Aperture m N P Q) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hd : m*P < N^40*b) (hw : Inside S x X (span P Q N)) (hj : j ∈ S) :
    FineTest S x t b X (span P Q N) Q := by
  rcases lt_or_ge b (B^2*Q^2) with hu|hu
  · exact Or.inl (easy_fourth s hQ hl hd hu)
  have hz : 0 < x j := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt (g _ hj).2.1)
  have hq := s.start.trans_le hQ.low
  let A : ℤ := 2*t j
  let C : ℤ := 2*t j*(X-x j:ℤ)
  refine Or.inr ⟨x j,A,C-(x j:ℤ)*t j,wide_radius m N P b (x j),Q^2,
    Nat.pow_pos hq,hQ.paired s hl hd,?_,?_⟩
  · rw [Int.natAbs_natCast]
    exact depth_price s hQ hl hp hb hz
  intro i hi
  have he := wide_tilt h g s hh hp hu hw hj i hi
  rw [show residual (x j) A (C-(x j:ℤ)*t j) ((x i:ℤ)-X) ((t i:ℤ)-0) =
    (x j:ℤ)*(t i-t j:ℤ)+2*t j*(x i-X:ℤ)+2*t j*(X-x j:ℤ) by unfold residual A C; ring]
  rw [← Int.natCast_natAbs] at he
  exact_mod_cast he

end

end Steps.Curve
