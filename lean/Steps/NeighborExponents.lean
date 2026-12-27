import Steps.ShiftSavings

/-! Simultaneous conclusions for every chain and every depth.
The starting point and the step are optimized on separate progressions. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing

def Results (m k u v : ℕ) : Prop :=
  EndGain m k u v ∧ Saving m k difference (m*v-u) v ∧ Saving m k start ((m-1)*v-u) v

theorem improved {m k r l : ℕ} (n : ℕ) (hm : 3 ≤ m) (hr : 2 ≤ r)
    (hl : 0 < l) (hk : 3 ≤ k) (he : k = r*l) :
    let z := Lifting.index k n ((r-1)*(k-1))
    Results m k (z.1+k*marked r l k*z.2) (z.2*height r l k) := by
  have hp := pair_stream n hr hl hk he
  have hk' : 0 < k := by omega
  exact ⟨higher n (by omega) hr hl hk he,savings hk' (normal_rows (by omega) hk') hp,
    savings hk' (reverse_rows hm hk') hp⟩

theorem seven_all {m : ℕ} (hm : 3 ≤ m) : Results m 7 88453 75852 :=
  improved 1 hm (by decide : 2 ≤ 7) (by decide : 0 < 1) (by decide) rfl

theorem nine_all {m : ℕ} (hm : 3 ≤ m) : Results m 9 230833 205200 :=
  improved 1 hm (by decide : 2 ≤ 3) (by decide : 0 < 3) (by decide) rfl

end Steps.Tree
