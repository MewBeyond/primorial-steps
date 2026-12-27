import Steps.MeshMove

/-! Integral dilation of a length with floor rounding. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


def dilate (b j m : ℕ) := b*m/j

variable {b j i k : ℕ}

lemma dilate_fraction (b : ℕ) (hj : 0 < j) (m : ℕ) :
    (dilate b j m:ℝ) ≤ (b:ℝ)/j*m ∧ (b:ℝ)/j*m ≤ (dilate b j m:ℝ)+1 := by
  unfold dilate
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (j:ℝ)),
    div_le_iff₀ (by positivity : 0 < (j:ℝ))]
  have hx : b*m ≤ (b*m/j+1)*j := by
    rw [add_mul,one_mul,mul_comm (b*m/j)]
    have := Nat.div_add_mod (b*m) j
    have := Nat.mod_lt (b*m) hj
    omega
  constructor
  · exact_mod_cast Nat.div_mul_le_self (b*m) j
  · exact_mod_cast hx

lemma dilate_ge (hj : 0 < j) (hb : j ≤ b) (m : ℕ) : m ≤ dilate b j m :=
  (Nat.le_div_iff_mul_le hj).mpr (by rw [mul_comm b]; exact Nat.mul_le_mul_left m hb)

lemma dilate_le (b j m : ℕ) : dilate b j m ≤ b*m := Nat.div_le_self _ _

lemma dilate_incr (hj : 0 < j) (hb : j ≤ b) (hi : i ≤ k) :
    (k:ℝ)-i ≤ (dilate b j k:ℝ)-dilate b j i := by
  have hv : (k-i) + dilate b j i ≤ dilate b j k := by
    apply (Nat.le_div_iff_mul_le hj).mpr
    rw [add_mul]
    refine (add_le_add (Nat.mul_le_mul_left _ hb) (Nat.div_mul_le_self _ _)).trans_eq ?_
    rw [mul_comm (k-i),← mul_add,Nat.sub_add_cancel hi]
  have hu : ((k-i:ℕ):ℝ) + dilate b j i ≤ dilate b j k := by exact_mod_cast hv
  rw [Nat.cast_sub hi] at hu
  linarith

lemma dilate_split (hj : 0 < j) (hb : j ≤ b) (i k : ℕ) :
    |(i:ℝ)-k| ≤ |(dilate b j i:ℝ)-dilate b j k| := by
  rcases le_total k i with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    exact (dilate_incr hj hb h).trans (le_abs_self _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),abs_sub_comm]
  exact (dilate_incr hj hb h).trans (le_abs_self _)

lemma dilate_move (b : ℕ) (hj : 0 < j) (i k : ℕ) :
    |(dilate b j i:ℝ)-dilate b j k| ≤ (b:ℝ)/j*|(k:ℝ)-i| + 1 := by
  have hk := dilate_fraction b hj k
  have hi := dilate_fraction b hj i
  have hh := mul_le_mul_of_nonneg_left (le_abs_self ((k:ℝ)-i)) (by positivity : 0 ≤ (b:ℝ)/j)
  have hh' := mul_le_mul_of_nonneg_left (neg_le_abs ((k:ℝ)-i)) (by positivity : 0 ≤ (b:ℝ)/j)
  rw [abs_le]
  constructor <;> linarith [hk.1,hk.2,hi.1,hi.2]


end

end Steps.Sampling
