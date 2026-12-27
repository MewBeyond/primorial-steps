import Steps.ReturnAverage
import Steps.ReturnEnd

/-! A simultaneous bound on the sum of the two-sided Hamming distances. -/

namespace Steps.Returns

open Finset Filter Steps.Sieve
open scoped Classical BigOperators

noncomputable section

variable {m n p q s t X Y U V H D i j r : ℕ} {c δ : ℝ}

open Real
variable {a b : ℕ}

def shift (Y j : ℕ) := (j+1)*stride Y

lemma shift_pos (Y j : ℕ) : 0 < shift Y j :=
  Nat.mul_pos (by omega) (Nat.pow_pos (primorial_pos _))

lemma shift_bound (hj : j ∈ range (trials Y)) : shift Y j ≤ 4^(6*Y) := by
  rw [shift,mul_comm]
  exact (Nat.mul_le_mul_left _ (mem_range.mp hj)).trans (test_max Y)

lemma hits (hy : 512 ≤ Y) (hj : j ∈ range (trials Y)) (X : ℕ) :
    (changes X (shift Y j):ℝ) ≤ (X:ℝ)*(12/(Y*log Y)) +
      ∑ i ∈ range X, score Y (ceiling X Y) (shift Y j+(i+1)) := by
  unfold changes
  rw [← sum_boole]
  refine le_trans ?_ (add_le_add (score_initial hy X (ceiling X Y)) le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum (fun i hi => mismatch (by omega : 0 < i+1) ?_ (dvd_mul_left (stride Y) (j+1)))
  have hx := mem_range.mp hi
  unfold ceiling
  rw [add_comm X]
  exact Nat.add_le_add (by rw [shift,mul_comm];exact Nat.mul_le_mul_left _ (mem_range.mp hj)) hx

lemma shift_row (hy : 512 ≤ Y) (hh : trials Y ≤ X) (t : ℕ) :
    (∑ i ∈ range X, score Y (ceiling X Y) (t+(i+1))) ≤ (X:ℝ)*(14/(Y*log Y)) := by
  have h := score_average hy (b:=1) (fun p _ _ => Nat.coprime_one_right _)
    (t+1) X (ceiling X Y)
  simp only [mul_one,show ∀ i : ℕ, t+1+i=t+(i+1) from fun _ => by omega] at h
  exact h.trans ((add_le_add le_rfl (end_real hy le_rfl hh)).trans_eq (by ring))

lemma shift_column (hy : 512 ≤ Y) (hh : X ≤ trials Y) (n : ℕ) :
    (∑ j ∈ range (trials Y), score Y (ceiling X Y) (shift Y j+n)) ≤
      (trials Y:ℝ)*(14/(Y*log Y)) := by
  have h := score_average hy (b:=stride Y) (fun _ hp hl => clean_stride hp hl)
    (stride Y+n) (trials Y) (ceiling X Y)
  have he (j : ℕ) : stride Y+n+j*stride Y = shift Y j+n := by unfold shift;ring
  simp only [he] at h
  exact h.trans ((add_le_add le_rfl (end_real hy hh le_rfl)).trans_eq (by ring))

lemma shifted_sum (hy : 512 ≤ Y) (X : ℕ) :
    (∑ j ∈ range (trials Y), ∑ i ∈ range X, score Y (ceiling X Y) (shift Y j+(i+1))) ≤
      (trials Y:ℝ)*X*(14/(Y*log Y)) := by
  rcases le_total (trials Y) X with h|h
  · refine (sum_le_sum (s:=range (trials Y)) (fun j _ => shift_row hy h (shift Y j))).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_assoc]
  rw [sum_comm]
  refine (sum_le_sum (s:=range X) (fun i _ => shift_column hy h (i+1))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

theorem rectangle (hy : 512 ≤ Y) (X : ℕ) :
    ∑ j ∈ range (trials Y), (changes X (shift Y j):ℝ) ≤
      (trials Y:ℝ)*X*(26/(Y*log Y)) := by
  refine (sum_le_sum (s:=range (trials Y)) (fun _ hj => hits hy hj X)).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  exact (add_le_add le_rfl (shifted_sum hy X)).trans_eq (by ring)


end

end Steps.Returns
