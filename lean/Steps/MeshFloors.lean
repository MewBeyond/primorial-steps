import Steps.MeshSlope

/-! Arithmetic progressions supply the required grids after floor rounding. -/

namespace Steps.Sampling

open Filter Topology MeasureTheory Complex Finset Steps.Inverse Steps.Contour Steps.PrimeLaw
open scoped Classical BigOperators ComplexConjugate

noncomputable section


open Steps.Slope

lemma dilate_box {N b j m : ℕ} (hN : 0 < N) (hj : 0 < j) (hb : j ≤ b)
    (hl : (N:ℝ)/2 ≤ m) (hu : (m:ℝ) ≤ 4*N) :
    FitsBox N (4*(b:ℝ)+1) (dilate b j m) := by
  refine ⟨hl.trans (Nat.cast_le.mpr (dilate_ge hj hb m)),?_⟩
  have hv : (dilate b j m:ℝ) ≤ (b:ℝ)*m := by exact_mod_cast dilate_le b j m
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  linarith only [hv,hn,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg b)]

variable {γ : ℝ} {s : ℕ → ℕ} {b j : ℕ}

theorem Moves.regular (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1) (hj : j ∈ units b) :
    RegularMesh (4*(b:ℝ)+1) (γ/8) (dilate b j) (fun i => dilate b j (s i)) := by
  obtain ⟨hj',hb,_⟩ := mem_units.mp hj
  have hb' := hj'.trans_le hb
  obtain ⟨n,hn⟩ := eventually_atTop.mp (h.close hp)
  filter_upwards [h.grid_bound hp hu (by positivity : 0 < (b:ℝ)/j),
    eventually_ge_atTop n,eventually_gt_atTop (0:ℕ)] with N hg hN hN'
  refine ⟨?_,fun i _ k _ => dilate_split hj' hb i k⟩
  intro i hi
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  obtain ⟨h₁,h₂⟩ := hn i (hN.trans hl)
  have h₃ : (N:ℝ) ≤ i := by exact_mod_cast hl
  have h₄ : (i:ℝ) < 2*N := by exact_mod_cast hr
  refine ⟨dilate_box hN' hj' hb (by linarith) (by linarith),
    dilate_box hN' hj' hb (by linarith) (by linarith),?_⟩
  exact (dilate_move b hj' i (s i)).trans (hg i hi)


end

end Steps.Sampling
