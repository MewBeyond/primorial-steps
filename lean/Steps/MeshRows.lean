import Steps.MeshEnergy

/-! An upper bound by absolute row sums, independent of the test phases. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section

def squareMass (η : ℝ) (f : ℝ → ℂ) := ∫ t : ℝ, density η t * ‖f t‖^2

variable {η : ℝ}

lemma squareMass_nn (η : ℝ) (f : ℝ → ℂ) : 0 ≤ squareMass η f :=
  integral_nonneg fun _ => mul_nonneg (density_pos _ _).le (sq_nonneg _)

lemma energy_formula (N : ℕ) (hη : 0 < η) (σ : ℝ) (x y : ℕ → ℝ) (c : ℕ → ℂ) :
    (squareMass η (packetSum N σ x y c):ℂ) =
      ∑ i ∈ blocks N, ∑ j ∈ blocks N,
        (c i * conj (c j)) * four η σ (x i) (y i) (x j) (y j) := by
  let F := fun i j t => (c i * conj (c j)) * mixed η σ (x i) (y i) (x j) (y j) t
  have hi (i j) : Integrable (F i j) := (mixed_int hη σ _ _ _ _).const_mul _
  have hj (i) : Integrable (fun t => ∑ j ∈ blocks N, F i j t) :=
    integrable_finset_sum _ (fun j _ => hi i j)
  rw [squareMass,← integral_complex_ofReal]
  simp_rw [packet_product]
  rw [integral_finset_sum _ (fun i _ => hj i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [F]
  rw [integral_const_mul,mixed_integral hη]

lemma row_bound {N : ℕ} (hη : 0 < η) (σ : ℝ) (x y : ℕ → ℝ) {c : ℕ → ℂ}
    (hc : ∀ i ∈ blocks N, ‖c i‖ ≤ 1) :
    squareMass η (packetSum N σ x y c) ≤
      ∑ i ∈ blocks N, ∑ j ∈ blocks N, ‖four η σ (x i) (y i) (x j) (y j)‖ := by
  rw [← Real.norm_of_nonneg (squareMass_nn _ _),← Complex.norm_real,energy_formula N hη]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul,norm_mul,norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hc i hi) (norm_nonneg _) (hc j hj))

end

end Steps.Sampling
