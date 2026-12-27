import Steps.RunUniform

/-! The ordinary least common multiple follows the cost across all nearby lengths. -/

namespace Steps.Slope.Race

open Filter Topology Finset Steps.Inverse Steps.Contour Steps.Sampling
open scoped Classical BigOperators

noncomputable section

variable {B : Finset ℕ} {C γ : ℝ}

def StableChanges (B : Finset ℕ) (C γ K : ℝ) (m : ℕ) :=
  ∀ n, CloseTo C γ m n → ∀ i ∈ entries B,
    |deviation i n-deviation i m| ≤ K*Real.sqrt m ∧
    |lcmDev i n-deviation i m| ≤ K*Real.sqrt m

lemma joint_changes (hc : 0 ≤ C) (hp : 0 < γ) (hu : γ ≤ 1)
    (he : Steps.Inverse.edge (B : Set ℕ) = 1/2) :
    ∃ K : ℝ, 0 ≤ K ∧ Preserves (StableChanges B C γ K) := by
  obtain ⟨D,hD,hd⟩ := all_variations hc hp hu he
  let q (i : ℕ × ℕ) := 2*i.1*Real.log 4
  have hq (i) : 0 ≤ q i := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  let L := ∑ i ∈ entries B, q i
  have hL : 0 ≤ L := sum_nonneg fun i _ => hq i
  have ht := (eventually_all_finset (entries B)).mpr
    (fun i _ => nearby_lengths C hp (4*(i.1+1)))
  refine ⟨D+2*L,by positivity,hd.weaken ?_⟩
  filter_upwards [ht] with m hm hv n hn i hi
  obtain ⟨hl,_,hs⟩ := hm i hi n hn
  have h₁ := hv i hi n hn
  have h₂ : |lcmDev i n-deviation i n| ≤ q i*Real.sqrt n := by
    rw [lcmDev,deviation,center,center,logCost,sub_sub_sub_cancel_right]
    exact lcm_error (entered.mp hi).2 hl
  have h₃ : q i ≤ L := single_le_sum (f:=q) (fun j _ => hq j) hi
  have h₄ := h₂.trans (mul_le_mul h₃ hs (by positivity) hL)
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),?_⟩
  exact (abs_sub_le _ (deviation i n) _).trans
    ((add_le_add h₄ h₁).trans_eq (by ring))

lemma move_excursion {ι : Type} {S : Finset ι} {z : ι} {s : Bool}
    {u v : ι → ℕ → ℝ} {A B K : ℝ} {m n : ℕ} (hz : z ∈ S)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hk : 0 ≤ K)
    (hm : Real.sqrt m ≤ 2*Real.sqrt n) (hn : Real.sqrt n ≤ 2*Real.sqrt m)
    (he : Excursion S u z s (2*A+K) B m)
    (hf : ∀ i ∈ S, |v i n-u i m| ≤ K*Real.sqrt m) :
    Excursion S v z s A (2*(B+K)) n := by
  constructor
  · have ht := hf z hz
    rw [← abs_sign s,abs_le] at ht
    linarith only [he.1,ht.2,mul_le_mul_of_nonneg_left hn hA]
  intro i hi hne
  have hd := abs_le.mp (hf i hi)
  have hv := abs_le.mp (he.2 i hi hne)
  rw [abs_le]
  constructor <;> linarith only [hd.1,hd.2,hv.1,hv.2,
    mul_le_mul_of_nonneg_left hm (add_nonneg hB hk)]


end

end Steps.Slope.Race
