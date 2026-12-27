import Steps.CurveFlat

/-! Parameters for a family of growing blocks, including cofactor and derivative bounds. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

structure Frame where
  r : ℕ
  s : ℕ

namespace Frame

variable (F : Frame)

def size := offset F.r (F.s+1)
def horizontal := F.r + 2*F.s
def breadth := F.horizontal+1
def degree := F.horizontal+F.s
def height := (F.degree+1)*F.size
def peak := F.height+F.breadth+F.s
def price := 1+2*F.peak+F.breadth
def count := F.horizontal+F.s*(21*F.s)

lemma breadth_size : F.breadth ≤ F.size := by
  unfold breadth horizontal size offset
  nlinarith

lemma vertical : F.s < F.breadth := by unfold breadth horizontal;omega

lemma pos : 0 < F.size := lt_of_lt_of_le ((Nat.zero_le _).trans_lt F.vertical) F.breadth_size

lemma room (M : ℤ) (h : (F.size:ℤ) ≤ M) : (F.breadth:ℤ) ≤ M :=
  (Int.ofNat_le.mpr F.breadth_size).trans h

lemma one (M : ℤ) (h : (F.size:ℤ) ≤ M) : 1 ≤ M :=
  le_trans (by exact_mod_cast F.pos : (1:ℤ) ≤ F.size) h

end Frame


end

end Steps.Curve
