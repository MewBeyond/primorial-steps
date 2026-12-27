import Steps.CurveSums

/-! Reflecting a block identifies the available translation powers with its divisibility depths. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {j i k d n l r : ℕ}

/-- Number of successive lower blocks containing the same power of u. -/
def room (r k : ℕ) :=
  min (vdeg r k) ((width r (vdeg r k)-1-udeg r k)/2)

def earlier (r k : ℕ) := offset r (vdeg r k-1)+udeg r k

lemma room_le (r k : ℕ) : room r k ≤ vdeg r k := min_le_left _ _

lemma room_step (h : d < room r k) :
    earlier r k < k ∧ udeg r (earlier r k) = udeg r k ∧
    vdeg r (earlier r k)+1 = vdeg r k ∧ d ≤ room r (earlier r k) := by
  have hh : udeg r k < width r (vdeg r k-1) := by
    unfold room width at *
    omega
  obtain ⟨hv,hu⟩ := lookup hh
  have ht : vdeg r k - 1 < vdeg r k := by unfold room at h;omega
  have he := Nat.add_lt_add_right (offset_strict r ht) (udeg r k)
  rw [decompose] at he
  refine ⟨he,hu,?_,?_⟩
  · rw [earlier,hv];omega
  rw [room,earlier,hv,hu]
  unfold room width at *
  omega

lemma block_room (r j : ℕ) :
    ∑ i ∈ range (width r j), room r (offset r j+i) = (r+j)*j := by
  rw [← block_depth,← sum_range_reflect (fun i => depth r (offset r j+i))]
  refine sum_congr rfl fun i hi => ?_
  have hh := mem_range.mp hi
  obtain ⟨hv,hu⟩ := lookup hh
  obtain ⟨hv',hu'⟩ := lookup (show width r j-1-i < width r j by omega)
  rw [room,hv,hu,depth,hv',hu']

lemma room_total : (∑ k : Fin 253, room 12 k.val) = 1045 := by
  change (∑ k : Fin (offset 12 11), room 12 k.val) = 1045
  rw [Fin.sum_univ_eq_sum_range (room 12),by_block]
  simp only [block_room]
  norm_num [sum_range_succ]

lemma remain_total : (∑ k : Fin 253, (vdeg 12 k.val-room 12 k.val)) = 440 := by
  have he : (∑ k : Fin 253, (vdeg 12 k.val-room 12 k.val))+
      (∑ k : Fin 253, room 12 k.val) = 1485 := by
    rw [← sum_add_distrib]
    simp only [Nat.sub_add_cancel (room_le _ _)]
    exact totals.2.1
  rw [room_total] at he
  omega


end

end Steps.Curve
