import Steps.MeshRows

/-! Counting pairs in a moving diagonal band. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section

def closeBlock (N i : ℕ) (e : ℝ) :=
  (blocks N).filter fun j : ℕ => |(i:ℝ)-j| ≤ 2*(N:ℝ)*e

lemma close_count (N i : ℕ) {e : ℝ} (he : 1 ≤ (N:ℝ)*e) :
    ((closeBlock N i e).card:ℝ) ≤ 5*(N:ℝ)*e := by
  let r := ⌊2*(N:ℝ)*e⌋₊
  have hle (u v : ℕ) (h : (u:ℝ)-v ≤ 2*(N:ℝ)*e) : u ≤ v+r := by
    rcases le_total u v with hu|hu
    · omega
    have h' : u-v ≤ r := Nat.le_floor (by rwa [Nat.cast_sub hu])
    omega
  have hsub : closeBlock N i e ⊆ Icc (i-r) (i+r) := by
    intro j hj
    obtain ⟨hl,hu⟩ := abs_le.mp (mem_filter.mp hj).2
    exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr (hle i j hu),hle j i (by linarith)⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hb : (closeBlock N i e).card ≤ 2*r+1 := by omega
  refine (Nat.cast_le.mpr hb).trans ?_
  have hr : (r:ℝ) ≤ 2*(N:ℝ)*e := Nat.floor_le (by linarith)
  push_cast
  linarith

def Mesh (N : ℕ) (K e : ℝ) (x y : ℕ → ℝ) :=
  (∀ i ∈ blocks N, Inside N K (x i) ∧ Inside N K (y i) ∧ |x i-y i| ≤ N*e^2) ∧
  ∀ i ∈ blocks N, ∀ j ∈ blocks N, |(i:ℝ)-j| ≤ |x i-x j|

variable {N i j : ℕ} {η σ K e : ℝ} {x y : ℕ → ℝ}

lemma Mesh.far (h : Mesh N K e x y) (hp : 0 ≤ e) (he : e ≤ 1)
    (hi : i ∈ blocks N) (hj : j ∈ blocks N) (hf : 2*(N:ℝ)*e < |(i:ℝ)-j|) :
    (N:ℝ)*e ≤ |x i-x j| ∧ (N:ℝ)*e ≤ |x i-y j| := by
  have hh := hf.trans_le (h.2 i hi j hj)
  have hn := (h.1 j hj).2.2.trans (mul_le_mul_of_nonneg_left (show e^2 ≤ e by nlinarith)
    (Nat.cast_nonneg _))
  have ht := abs_sub_le (x i) (y j) (x j)
  rw [abs_sub_comm (y j)] at ht
  constructor <;> linarith [show 0 ≤ (N:ℝ)*e by positivity]

end

end Steps.Sampling
