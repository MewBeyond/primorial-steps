import Steps.CurveFrame
import Steps.CurveRoom

/-! Closed forms for the three exponent sums, without expanding large determinants. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

namespace Frame

def totalU (F : Frame) := ∑ k : Fin F.size, udeg F.r k.val
def totalV (F : Frame) := ∑ k : Fin F.size, vdeg F.r k.val
def saved (F : Frame) := ∑ k : Fin F.size, depth F.r k.val

variable {r s n : ℕ}

lemma half_block (r j : ℕ) :
    6*(width r j*(width r j-1)/2) = 3*(r+2*j+1)*(r+2*j) := by
  unfold width
  rw [Nat.add_sub_cancel]
  generalize r+2*j = a
  have hd : 2 ∣ (a+1)*a := by
    rcases Nat.even_or_odd a with ⟨u,h⟩|⟨u,h⟩
    · exact dvd_mul_of_dvd_right ⟨u,by omega⟩ _
    exact dvd_mul_of_dvd_left ⟨u+1,by omega⟩ _
  rw [show 6=3*2 by decide,mul_assoc,Nat.mul_div_cancel' hd,mul_assoc]

lemma formula_u (r s : ℕ) :
    6*(∑ j ∈ range (s+1), width r j*(width r j-1)/2) =
      (s+1)*(3*r*(r+1)+6*r*s+3*s+2*s*(2*s+1)) := by
  induction s with
  | zero => rw [sum_range_one,half_block];ring
  | succ s ih =>
    rw [sum_range_succ,mul_add,ih,half_block]
    ring

lemma formula_v (r s : ℕ) :
    6*(∑ j ∈ range (s+1), width r j*j) = (s+1)*s*(3*r+4*s+5) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,mul_add,ih,width]
    ring

lemma formula_depth (r s : ℕ) :
    6*(∑ j ∈ range (s+1), (r+j)*j) = (s+1)*s*(3*r+2*s+1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

theorem formulas (F : Frame) :
    6*F.totalU = (F.s+1)*(3*F.r*(F.r+1)+6*F.r*F.s+3*F.s+2*F.s*(2*F.s+1)) ∧
    6*F.totalV = (F.s+1)*F.s*(3*F.r+4*F.s+5) ∧
    6*F.saved = (F.s+1)*F.s*(3*F.r+2*F.s+1) := by
  unfold totalU totalV saved size
  rw [Fin.sum_univ_eq_sum_range (udeg F.r),Fin.sum_univ_eq_sum_range (vdeg F.r),
    Fin.sum_univ_eq_sum_range (depth F.r),by_block,by_block,by_block]
  simp only [block_u,block_v,block_depth]
  exact ⟨formula_u _ _,formula_v _ _,formula_depth _ _⟩

lemma translated (F : Frame) :
    (∑ k : Fin F.size, Steps.Curve.room F.r k.val) = F.saved := by
  unfold saved size
  rw [Fin.sum_univ_eq_sum_range (Steps.Curve.room F.r),Fin.sum_univ_eq_sum_range (depth F.r),
    by_block,by_block]
  simp only [block_room,block_depth]

lemma untranslated (F : Frame) :
    (∑ k : Fin F.size, (vdeg F.r k.val-Steps.Curve.room F.r k.val)) = F.totalV-F.saved := by
  have h : (∑ k : Fin F.size, (vdeg F.r k.val-Steps.Curve.room F.r k.val))+
      (∑ k : Fin F.size, Steps.Curve.room F.r k.val) = F.totalV := by
    rw [← sum_add_distrib]
    simp only [Nat.sub_add_cancel (room_le _ _),totalV]
  rw [F.translated] at h
  exact (Nat.eq_sub_of_add_eq h)

end Frame


end

end Steps.Curve
