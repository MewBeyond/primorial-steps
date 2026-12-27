import Steps.CurveFrames

/-! Count the factors that allow an affine correction after all vertical shifts. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {r i j k d : ℕ}

def slots (r k : ℕ) := min (vdeg r k) (r-udeg r k)

lemma slots_le (r k : ℕ) : slots r k ≤ vdeg r k := min_le_left _ _

lemma slots_step (h : d < slots r k) {i : ℕ} (hi : i ≤ 1) :
    earlier r k+i < k ∧ udeg r (earlier r k+i) = udeg r k+i ∧
    vdeg r (earlier r k+i)+1 = vdeg r k ∧ d ≤ slots r (earlier r k+i) := by
  have hh : udeg r k+i < width r (vdeg r k-1) := by
    unfold slots at h
    unfold width
    omega
  obtain ⟨hv,hu⟩ := lookup hh
  have ht : vdeg r k - 1 < vdeg r k := by unfold slots at h;omega
  have he := Nat.add_lt_add_left hh (offset r (vdeg r k-1))
  rw [← block_end,show vdeg r k-1+1 = vdeg r k by omega] at he
  have hl := he.trans_le (layer r k).1
  unfold earlier
  rw [Nat.add_assoc]
  refine ⟨hl,hu,?_,?_⟩
  · rw [hv];omega
  rw [slots,hv,hu]
  unfold slots at h
  omega

lemma slots_room (r k : ℕ) : slots r k ≤ room r k := by
  unfold slots room width
  omega

lemma room_all (h : udeg r k ≤ r) : room r k = vdeg r k := by
  unfold room width
  omega

lemma twice_range (j : ℕ) : 2*(∑ i ∈ range j, i)+j = j^2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ];nlinarith

lemma slots_block (hj : j ≤ r) :
    2*(∑ i ∈ range (width r j), slots r (offset r j+i))+j^2 = 2*r*j+j := by
  have he : ∑ i ∈ range (width r j), slots r (offset r j+i) =
      ∑ i ∈ range (r+1+2*j), min j (r-i) := by
    rw [show r+1+2*j=width r j by unfold width;omega]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hv,hu⟩ := lookup (mem_range.mp hi)
    rw [slots,hv,hu]
  have h₀ (i : ℕ) : min j (r-(r+1+i)) = 0 := by omega
  have h₁ : ∑ i ∈ range j, min j i = ∑ i ∈ range j, i :=
    sum_congr rfl fun i hi => min_eq_right (mem_range.mp hi).le
  have h₂ (i : ℕ) : min j (j+i) = j := min_eq_left (by omega)
  have h₃ : ∑ i ∈ range (r+1), min j (r-i) = ∑ i ∈ range (r+1), min j i := by
    simpa using sum_range_reflect (fun i => min j i) (r+1)
  rw [he,sum_range_add,h₃,show r+1 = j+(r-j+1) by omega,sum_range_add,h₁]
  simp only [show j+(r-j+1)=r+1 by omega,h₀,h₂,sum_const_zero,add_zero,sum_const,card_range,smul_eq_mul]
  nlinarith [congrArg (· * j) (Nat.sub_add_cancel hj),twice_range j]

lemma total_slots {s : ℕ} (hs : s ≤ r) :
    6*(∑ j ∈ range (s+1), ∑ i ∈ range (width r j), slots r (offset r j+i))+
      (s+1)*s*s = (s+1)*s*(3*r+1) := by
  induction s with
  | zero =>
    rw [sum_range_one]
    have hh := slots_block (Nat.zero_le r)
    norm_num at hh ⊢
    omega
  | succ s ih =>
    rw [sum_range_succ]
    have hv := ih (by omega)
    have hx := slots_block hs
    nlinarith

def Frame.sloped (F : Frame) := ∑ k : Fin F.size, slots F.r k.val

lemma sloped_sum (F : Frame) (hs : F.s ≤ F.r) :
    6*F.sloped+(F.s+1)*F.s*F.s = (F.s+1)*F.s*(3*F.r+1) := by
  rw [Frame.sloped,Frame.size,Fin.sum_univ_eq_sum_range (slots F.r),by_block]
  exact total_slots hs

def angled : Frame := ⟨118,102⟩

lemma angled_shape :
    angled.totalU = 118*22763 ∧ angled.totalV = 59*22763 ∧
    angled.saved = 43*22763 ∧ angled.sloped = 253*1751 := by
  obtain ⟨h₁,h₂,h₃⟩ := angled.formulas
  have h₄ := sloped_sum angled (by decide)
  norm_num only [angled] at h₁ h₂ h₃ h₄ ⊢
  omega


end

end Steps.Curve
