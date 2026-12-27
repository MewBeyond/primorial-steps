import Steps.MeshFar

/-! Expansion of a finite weighted square into four correlation terms. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section

def blocks (N : ℕ) := Finset.Ico N (2*N)

lemma card_blocks (N : ℕ) : (blocks N).card = N := by
  rw [blocks,Nat.card_Ico]
  omega

def packetSum (N : ℕ) (σ : ℝ) (x y : ℕ → ℝ) (c : ℕ → ℂ) (t : ℝ) :=
  ∑ i ∈ blocks N, c i * (node σ (x i) t - node σ (y i) t)

def mixed (η σ x y z w t : ℝ) :=
  (pair η σ x z t - pair η σ y z t) - (pair η σ x w t - pair η σ y w t)

def four (η σ x y z w : ℝ) :=
  (gram η σ x z - gram η σ y z) - (gram η σ x w - gram η σ y w)

lemma mixed_eval (η σ x y z w t : ℝ) :
    mixed η σ x y z w t =
      density η t * ((node σ x t - node σ y t) * conj (node σ z t - node σ w t)) := by
  simp only [mixed,pair,map_sub]
  ring

lemma mixed_int {η : ℝ} (hη : 0 < η) (σ x y z w : ℝ) : Integrable (mixed η σ x y z w) :=
  ((pair_int hη σ x z).sub (pair_int hη σ y z)).sub
    ((pair_int hη σ x w).sub (pair_int hη σ y w))

lemma mixed_integral {η : ℝ} (hη : 0 < η) (σ x y z w : ℝ) :
    (∫ t : ℝ, mixed η σ x y z w t) = four η σ x y z w := by
  have h (v) : Integrable (fun t => pair η σ x v t - pair η σ y v t) :=
    (pair_int hη σ x v).sub (pair_int hη σ y v)
  unfold mixed
  rw [integral_sub (h z) (h w),integral_sub (pair_int hη _ _ _) (pair_int hη _ _ _),
    integral_sub (pair_int hη _ _ _) (pair_int hη _ _ _)]
  simp only [pair_integral,four]

lemma packet_product (N : ℕ) (η σ : ℝ) (x y : ℕ → ℝ) (c : ℕ → ℂ) (t : ℝ) :
    (↑(density η t * ‖packetSum N σ x y c t‖^2:ℝ):ℂ) =
      ∑ i ∈ blocks N, ∑ j ∈ blocks N,
        (c i * conj (c j)) * mixed η σ (x i) (y i) (x j) (y j) t := by
  rw [ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,packetSum,map_sum,
    sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,mixed_eval]
  ring

end

end Steps.Sampling
