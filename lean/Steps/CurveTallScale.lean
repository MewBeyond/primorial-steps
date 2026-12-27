import Steps.CurveCost
import Steps.MeshIndex

/-! Choose a prime scale depending on the horizontal layer. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Steps.Sampling

set_option exponentiation.threshold 60000

variable {m N b Q P U V L a : ℕ}

lemma gain_power {d e : ℕ} (hn : 1 < N) (hm : N^50000 ≤ m) (h : d < 50000*e) :
    N^d < m^e := by
  have ht := (Nat.pow_lt_pow_iff_right hn).mpr h
  rw [pow_mul] at ht
  exact ht.trans_le (Nat.pow_le_pow_left hm _)

lemma choose_root {r u v : ℕ} (hr : 0 < r) (hv : 0 < v) (hu : v ≤ u) (hn : 2^r ≤ N) :
    ∃ Q : ℕ, 0 < Q ∧ v*Q^r ≤ u ∧ u ≤ N*(v*Q^r) := by
  obtain ⟨hl,hh⟩ := pIndex_span hr (u/v)
  let Q := pIndex r (u/v)
  have hq : 0 < Q := by
    by_contra! h
    have hz : pIndex r (u/v) = 0 := Nat.eq_zero_of_le_zero h
    rw [hz,zero_add,one_pow] at hh
    exact hh.not_ge (Nat.one_le_div_iff hv |>.mpr hu)
  refine ⟨Q,hq,by rw [mul_comm];exact (Nat.le_div_iff_mul_le hv).mp hl,?_⟩
  calc
    _ ≤ v*(Q+1)^r := by rw [mul_comm];exact ((Nat.div_lt_iff_lt_mul hv).mp hh).le
    _ ≤ v*(2*Q)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^r*(v*Q^r) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hn

structure Pin (m N P Q b : ℕ) : Prop where
  high : 1 < N
  ample : N^50000 ≤ m
  layer : 0 < P
  aux : 0 < Q
  quota : Q^580 ≤ m^31*P^116
  reach : m^31*P^116 ≤ N*Q^580
  limit : b^10 ≤ N*m^29

lemma Pin.length (h : Pin m N P Q b) : N ≤ m :=
  (Nat.le_self_pow (by decide : 50000 ≠ 0) _).trans h.ample

lemma Pin.ordered (h : Pin m N P Q b) : N ≤ Q := by
  have hp := h.layer
  apply (Nat.pow_le_pow_iff_left (by decide : 580 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt h.high)
  rw [← pow_succ']
  exact (gain_power h.high h.ample (by decide : 581 < 50000*31)).le.trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans h.reach)

lemma step_of (hn : N ≤ m) (hz : b^10 ≤ N*m^29) : b ≤ m^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
  exact hz.trans ((Nat.mul_le_mul_right _ hn).trans_eq (by ring))

lemma Pin.step (h : Pin m N P Q b) : b ≤ m^3 := step_of h.length h.limit

lemma Pin.windows (h : Pin m N P Q b) (hp : m^2*P^2 ≤ N^5*b) : (N^4*Q)*N ≤ m := by
  have hm := (Nat.zero_lt_of_lt h.high).trans_le h.length
  have hs : N^5 ≤ m := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt h.high)
    (by decide : 5 ≤ 50000)).trans h.ample
  have hl : P ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
    exact hp.trans ((Nat.mul_le_mul hs h.step).trans_eq (by ring))
  have hq : Q^580 ≤ m^147 := h.quota.trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 116)).trans_eq (by ring))
  apply (Nat.pow_le_pow_iff_left (by decide : 580 ≠ 0)).mp
  calc
    _ = N^2900*Q^580 := by ring
    _ ≤ m^433*m^147 := Nat.mul_le_mul (gain_power h.high h.ample (by decide)).le hq
    _ = _ := by ring

lemma Pin.diameter (h : Pin m N P Q b) (hb : 0 < b) (hp : m^2*P^2 ≤ N^5*b) :
    span P Q N ^ 4 < b*Q^4 := by
  have hq := h.aux
  have hm := (Nat.zero_lt_of_lt h.high).trans_le h.length
  have hx : N^30 < m^1 := gain_power h.high h.ample (by decide)
  refine Nat.lt_of_mul_lt_mul_right (a:=m^4) ?_
  unfold span
  calc
    _ = N^20*Q^4*(m^2*P^2)^2 := by ring
    _ ≤ N^20*Q^4*(N^5*b)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
    _ = N^30*(Q^4*b*b) := by ring
    _ < m^1*(Q^4*b*b) := Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ ≤ m^1*(Q^4*b*m^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.step)
    _ = _ := by ring

end

end Steps.Curve
