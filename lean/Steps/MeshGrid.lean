import Steps.MeshBlend

/-! Translation by a common bounded parameter preserves all spacing assumptions. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


def FitsBox (N K : ℝ) (n : ℕ) := N/2 ≤ (n:ℝ) ∧ (n:ℝ)+1 ≤ K*N

def Grid (N : ℕ) (K e : ℝ) (x y : ℕ → ℕ) :=
  (∀ i ∈ blocks N, FitsBox N K (x i) ∧ FitsBox N K (y i) ∧
      |(x i:ℝ)-y i| ≤ N*e^2) ∧
    ∀ i ∈ blocks N, ∀ j ∈ blocks N, |(i:ℝ)-j| ≤ |(x i:ℝ)-x j|

def clipU (u : ℝ) := min 1 (max 0 u)

def moveBy (x : ℕ → ℕ) (u : ℝ) (i : ℕ) := (x i:ℝ) + clipU u

lemma clipU_mem (u : ℝ) : clipU u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma clipU_eq {u : ℝ} (h : u ∈ Iu) : clipU u = u := by
  rw [clipU,max_eq_right h.1.le,min_eq_right h.2]

@[fun_prop] lemma clipU_cont : Continuous clipU := by unfold clipU; fun_prop

variable {N : ℕ} {σ K e : ℝ} {x y : ℕ → ℕ}

lemma FitsBox.pos {n : ℕ} (h : FitsBox N K n) (hN : 0 < N) : 0 < n := by
  have hp : 0 < (n:ℝ) := (half_pos (show 0 < (N:ℝ) by positivity)).trans_le h.1
  exact_mod_cast hp

lemma FitsBox.shift {n : ℕ} (h : FitsBox N K n) (u : ℝ) :
    Inside N K ((n:ℝ)+clipU u) := by
  obtain ⟨hl,hu⟩ := clipU_mem u
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

lemma Grid.mesh (h : Grid N K e x y) (u : ℝ) :
    Mesh N K e (moveBy x u) (moveBy y u) := by
  constructor
  · intro i hi
    obtain ⟨hx,hy,hxy⟩ := h.1 i hi
    exact ⟨hx.shift u,hy.shift u,by simpa only [moveBy,add_sub_add_right_eq_sub] using hxy⟩
  · intro i hi j hj
    simpa only [moveBy,add_sub_add_right_eq_sub] using h.2 i hi j hj


end

end Steps.Sampling
