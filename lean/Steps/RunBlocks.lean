import Steps.MeshSpan
import Steps.RunDensity

/-! A length count gives a block count with positive lower density in the block index. -/

namespace Steps.Slope.Race

open Filter Topology Finset Steps.Inverse Steps.Contour Steps.Sampling
open scoped Classical BigOperators

noncomputable section

variable {P Q : ℕ → Prop} {r : ℕ}

def blockCap (r D : ℕ) := r * 2^(r-1) * D^(r-1)

lemma block_size {D n j : ℕ} (hj : 0 < j) (hu : j ≤ D*n) (r : ℕ) :
    (Ico (j^r) ((j+1)^r)).card ≤ blockCap r D*n^(r-1) := by
  rw [Nat.card_Ico,Nat.sub_le_iff_le_add]
  have hw := width_bound r hj
  have hd := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) j)
    (show (j:ℝ) ≤ D*(n:ℝ) by exact_mod_cast hu) (r-1)
  rw [mul_pow] at hd
  have hv := hw.trans (mul_le_mul_of_nonneg_left hd
    (by unfold spanConst; positivity))
  rw [← mul_assoc] at hv
  unfold spanConst at hv
  unfold blockCap
  exact_mod_cast (sub_le_iff_le_add.mp hv)

lemma index_between (hr : 0 < r) {n m D : ℕ} (h : m ∈ Icc (n^r) (D*n^r)) :
    pIndex r m ∈ Icc n (D*n) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  obtain ⟨ha,hb⟩ := pIndex_span hr m
  have hw : m ≤ (D*n)^r := by
    rw [mul_pow]
    exact hu.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow hr.ne' D))
  apply mem_Icc.mpr
  constructor
  · by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h r).trans hl)) hb
  · by_contra! h
    exact (not_lt_of_ge (ha.trans hw)) (pow_lt_pow_left₀ h (Nat.zero_le _) hr.ne')

theorem count_blocks (hr : 0 < r) (h : Thick P)
    (hg : ∀ᶠ m : ℕ in atTop, P m → Q (pIndex r m)) : Thick Q := by
  obtain ⟨D,hD,c,hc,h⟩ := h
  have hp : 0 < blockCap r D := by unfold blockCap; positivity
  refine ⟨D,hD,c/blockCap r D,by positivity,?_⟩
  obtain ⟨L,hL⟩ := eventually_atTop.mp hg
  filter_upwards [(power_limit hr).eventually h,(power_limit hr).eventually
    (eventually_ge_atTop L),eventually_gt_atTop (0:ℕ)] with n hn hl hn'
  let T := (Icc n (D*n)).filter Q
  let F (j : ℕ) := Ico (j^r) ((j+1)^r)
  have hs : (Icc (n^r) (D*n^r)).filter P ⊆ T.biUnion F := by
    intro m hm
    obtain ⟨hm₁,hm₂⟩ := mem_filter.mp hm
    exact mem_biUnion.mpr ⟨pIndex r m,mem_filter.mpr ⟨index_between hr hm₁,
      hL m (hl.trans (mem_Icc.mp hm₁).1) hm₂⟩,mem_Ico.mpr (pIndex_span hr m)⟩
  have hh (j) (hj : j ∈ T) : (F j).card ≤ blockCap r D*n^(r-1) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hj).1
    exact block_size (hn'.trans_le h₁) h₂ _
  have hv := hn.trans (Nat.cast_le.mpr ((card_le_card hs).trans
    (card_biUnion_le_card_mul T F _ hh)))
  change c*↑(n^r) ≤ (_:ℝ) at hv
  push_cast at hv
  rw [show (n:ℝ)^r = n * (n:ℝ)^(r-1) by
    conv => lhs; rw [← Nat.succ_pred_eq_of_pos hr,pow_succ']
    rfl] at hv
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^(r-1) by positivity)
  change _ ≤ (T.card:ℝ) * blockCap r D * _
  linarith only [hv]


end

end Steps.Slope.Race
