import Steps.CurveCoefficients
import Steps.CurveDerivative

/-! Uniform control of the recovered coefficients and of their successive derivatives. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {M : ℤ} {g : ℕ → ℤ → ℤ}
  {x t z v c p : ℤ} {n j e i k : ℕ}

variable {F : Frame}

def Small (S : Finset ι) (u : ι → ℤ) (M : ℤ) (e n : ℕ) (g : ℕ → ℤ → ℤ) :=
  ∀ j ≤ n, ∀ i ∈ S, |g j (u i)| ≤ M^e

lemma Small.down {T : Finset ι} (hs : Small S u M e n g) (ht : T ⊆ S) : Small T u M e n g :=
  fun j hj i hi => hs j hj i (ht hi)

lemma Small.differentiate (hs : Small S u M e (n+1) g) (hm : (F.size:ℤ) ≤ M) (hn : n < F.s) :
    Small S u M (e+1) n (diff g) := by
  intro j hj i hi
  have hr := F.room M hm
  have hx := F.vertical
  have hp : 0 ≤ M := by omega
  rw [diff,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ j+1),pow_succ']
  exact mul_le_mul (by omega) (hs (j+1) (by omega) i hi) (abs_nonneg _) hp

lemma sum_height {f : ℕ → ℤ} (hm : (F.size:ℤ) ≤ M) (hn : n ≤ F.breadth) (hx : |x| ≤ M)
    (hf : ∀ i < n, |f i| ≤ M^e) :
    |valAt n f x| ≤ M^(e+F.breadth) := by
  have hp := F.one M hm
  have hv := F.room M hm
  unfold Frame.breadth at hn hv
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht (i) (hi : i ∈ range n) : |x^i * f i| ≤ M^F.horizontal*M^e := by
    have hi := mem_range.mp hi
    rw [abs_mul,abs_pow]
    exact mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hx _).trans
      (pow_le_pow_right₀ hp (by omega))) (hf i hi) (abs_nonneg _) (by positivity)
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by omega : (n:ℤ) ≤ M) (by positivity)).trans_eq
    (by rw [← pow_add,← pow_succ',show F.horizontal+e+1=e+F.breadth by unfold Frame.breadth;omega])

lemma block_small {a : ℕ → ℤ} (h : Fits S u y M) (hm : (F.size:ℤ) ≤ M)
    (hs : Certificate F S u y M a) (hn : n ≤ F.s) : Small S u M (F.height+F.breadth) n (block F.r a) := by
  intro j hj i hi
  exact sum_height (e:=F.height) hm
    (by unfold width Frame.breadth Frame.horizontal;omega)
    (h.2 _ hi).1 (fun _ _ => hs.2.1 _)

lemma derivative_price (hs : Small S u M e (n+1) g) (hm : (F.size:ℤ) ≤ M)
    (hn : n < F.s) (he : e+n+1 ≤ F.peak) (ht : |t| ≤ M)
    {i : ι} (hi : i ∈ S) :
    |form n (diff g) (u i) t| ≤ M^(F.peak+F.breadth) := by
  have hv := F.vertical
  have hm' := F.one M hm
  exact (sum_height (e:=e+1) (n:=n+1) (f:=fun j => diff g j (u i)) hm (by omega) ht
    (fun j hj => hs.differentiate hm hn j (by omega) i hi)).trans
    (pow_le_pow_right₀ (by omega) (by omega))


end

end Steps.Curve
