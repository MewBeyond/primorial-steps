import Steps.CurveNarrowGrid

/-! The eight-column minor admits the first three vertical translations. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
section

def shift8 (T : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) +
    (if 3 ≤ j.val ∧ j.val < 6 then if i.val = j.val-3 then -T else 0 else 0)

lemma det_shift8 (T : ℤ) : (shift8 T).det = 1 := by
  have ht : (shift8 T).BlockTriangular id := by
    intro i j hij
    change j.val < i.val at hij
    simp [shift8,show i ≠ j by omega,show i.val ≠ j.val-3 by omega]
  rw [Matrix.det_of_upperTriangular ht]
  refine prod_eq_one fun i _ => ?_
  simp only [shift8,Matrix.of_apply]
  split_ifs <;> omega

def adjusted8 (x t T : ℤ) (j : ℕ) :=
  if j < 6 then thin x (t-T) j else thin x t j

lemma apply_shift8 (x t T : ℤ) (j : Fin 8) :
    ∑ i : Fin 8, thin x t i.val * shift8 T i j = adjusted8 x t T j.val := by
  have he : ∑ i : Fin 8, thin x t i.val * (if i = j then (1:ℤ) else 0) =
      thin x t j.val := by simp
  simp only [shift8,Matrix.of_apply,mul_add,sum_add_distrib,he]
  split_ifs with h
  · have h₀ : ¬ j.val < 3 := by omega
    rw [Fin.sum_univ_eq_sum_range
      (fun i => thin x t i * (if i = j.val-3 then -T else 0))]
    simp [mul_ite,show j.val-3 < 8 by omega,adjusted8,h.2,thin,h₀,
      show j.val-3 < 3 by omega]
    ring
  by_cases hj : j.val < 6
  · simp [adjusted8,hj,thin,show j.val < 3 by omega]
  simp [adjusted8,hj]

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a b X T U V W : ℤ}

lemma eight_thin {x t : ℤ} (hx : |x| ≤ U) (hy : |t-T| ≤ V) (ht : |t| ≤ W) (j : ℕ) :
    |adjusted8 x t T j| ≤ (if j < 6 then thin U V j else thin U W j) := by
  unfold adjusted8 thin
  split_ifs
  all_goals first
    | rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hx _
    | rw [abs_mul,abs_pow];exact mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg _) hx _)
        (by positivity) ((abs_nonneg _).trans hy)
    | rw [abs_mul,abs_pow];exact mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) hx _)
        (by positivity) ((abs_nonneg _).trans ht)

lemma eight_cost (U V W : ℤ) :
    ∏ j : Fin 8, (if j.val < 6 then thin U V j.val else thin U W j.val) =
      U^13*V^3*W^2 := by
  norm_num [Fin.prod_univ_succ,thin]
  ring

lemma shift8_thin (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i-T| ≤ V)
    (ht : ∀ i ∈ S, |y i| ≤ W) {w : Fin 8 → ι} (hw : ∀ i, w i ∈ S) (i j : Fin 8) :
    |(narrow u y w * shift8 T) i j| ≤ if j.val < 6 then thin U V j.val else thin U W j.val := by
  simp only [Matrix.mul_apply,narrow,Matrix.of_apply]
  rw [apply_shift8]
  exact eight_thin (hx _ (hw i)) (hy _ (hw i)) (ht _ (hw i)) _

lemma eight_matrix (A : Matrix (Fin 8) (Fin 8) ℤ)
    (h : ∀ i j, |A i j| ≤ if j.val < 6 then thin U V j.val else thin U W j.val) :
    |A.det| ≤ (Nat.factorial 8:ℤ)*U^13*V^3*W^2 := by
  have hb := det_columns A _ h
  rw [eight_cost,← mul_assoc,← mul_assoc] at hb
  exact hb

lemma eight_bound (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i-T| ≤ V)
    (ht : ∀ i ∈ S, |y i| ≤ W) {w : Fin 8 → ι} (hw : ∀ i, w i ∈ S) :
    |(narrow u y w).det| ≤ (Nat.factorial 8:ℤ)*U^13*V^3*W^2 := by
  exact le_trans (le_of_eq (congrArg (fun z : ℤ => |z|) (det_preserve (narrow u y w) (shift8 T) (det_shift8 T)).symm))
    (eight_matrix _ (shift8_thin hx hy ht hw))

end

variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M Q N : ℕ} {F : Frame}

theorem eight_grid (h : Grid S x t a b X 0 U W M) (hc : a.Coprime b)
    (hr : Ready F M Q N) (ht : b ≤ M) (hb : 0 < b)
    (hd : Charges M N) (hk : 4^b.primeFactors.card ≤ N)
    (hy : ∀ i ∈ S, t i ≤ T+V ∧ T ≤ t i+V)
    (h₀ : U^4 < b*Q^4) (h₁ : F.size.factorial*U^F.totalU*V^F.saved*W^(F.totalV-F.saved) < b^F.saved)
    (h₂ : Nat.factorial 8*U^13*V^3*W^2 < b^3*Q^28) :
    S.card ≤ 21*(N^4*Q) := by
  obtain ⟨u,y,hf,hu,hx,hw,he,rfl,rfl⟩ := h.cast
  obtain ⟨hm,hn,hc₀,hq,hs⟩ := hr
  simp only [Nat.cast_zero] at he hf hw
  have ht' (i) (h' : i ∈ S) : |(t i:ℤ)-0-T| ≤ (V:ℤ) := by
    have := hy _ h'
    rw [abs_le]
    omega
  refine count_frame (u:=fun i => (x i:ℤ)-X) (y:=fun i => (t i:ℤ)-0)
    (F:=F) (b:=(b:ℤ)) ?_ hs (by exact_mod_cast hm)
    (by omega) (by simpa using ht) hn hc₀ hq hu hf (frame_drop hx ht' hw he (by exact_mod_cast h₁))
  refine thin_slice (j:=4) (e:=27) (c:=3) (by decide) (by decide) (three_thin _)
    hb (grid_coprime hc) hd hk hf hu (grid_span h) h₀ he ?_
  rw [show 4+4 = (8:ℕ) by decide,show 27+1=(28:ℕ) by decide]
  intro w hw'
  exact (eight_bound hx ht' hw hw').trans_lt (by exact_mod_cast h₂)


end

end Steps.Curve
