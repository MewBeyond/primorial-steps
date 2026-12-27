import Steps.ShortData
import Steps.ShortSeven

/-! Kernel computation of each equality, including the arithmetic specialization. -/

namespace Steps.Coeffs.Seven

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem base : raw 0 (times (power (minusOne 1) 7) F) = -s := rfl

theorem leaf : diff (times (power (minusOne 1) 7) F) =
    times [scale] (power (minusOne 7) 6) := rfl

theorem reducing : plus [0,D] (times F T) = U := rfl

theorem sample : residue c (D*(s*b^7)) U = D*w := rfl

theorem integral : residue w (s*b^7) F = 0 := rfl

theorem step2 : power F 2 = P2 := rfl

theorem step4 : power F 4 = P4 := by
  change times F (times F (power F 2)) = _
  rw [step2]
  rfl

theorem step6 : power F 6 = P6 := by
  change times F (times F (power F 4)) = _
  rw [step4]
  rfl

theorem lift_power : diff U = times R (power F 6) := by
  rw [step6]
  rfl

theorem data : Data 7 7 s b D w scale c F T U R :=
  ⟨by decide,by decide,rfl,rfl,base,leaf,reducing,lift_power,sample,integral⟩

end Steps.Coeffs.Seven
