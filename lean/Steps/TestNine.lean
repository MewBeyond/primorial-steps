import Steps.ShortData
import Steps.ShortNine

/-! Kernel computation of each equality, including the arithmetic specialization. -/

namespace Steps.Coeffs.Nine

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem base : raw 0 (times (power (minusOne 1) 9) F) = -s := rfl

theorem leaf : diff (times (power (minusOne 1) 9) F) =
    times [scale] (power (minusOne 3) 8) := rfl

theorem reducing : plus [0,D] (times F T) = U := rfl

theorem sample : residue c (D*(s*b^9)) U = D*w := rfl

theorem integral : residue w (s*b^9) F = 0 := rfl

theorem step2 : power F 2 = P2 := rfl

theorem step4 : power F 4 = P4 := by
  change times F (times F (power F 2)) = _
  rw [step2]
  rfl

theorem step6 : power F 6 = P6 := by
  change times F (times F (power F 4)) = _
  rw [step4]
  rfl

theorem step8 : power F 8 = P8 := by
  change times F (times F (power F 6)) = _
  rw [step6]
  rfl

theorem lift_power : diff U = times R (power F 8) := by
  rw [step8]
  rfl

theorem data : Data 3 9 s b D w scale c F T U R :=
  ⟨by decide,by decide,rfl,rfl,base,leaf,reducing,lift_power,sample,integral⟩

end Steps.Coeffs.Nine
