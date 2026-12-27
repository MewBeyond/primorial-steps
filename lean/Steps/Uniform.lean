import Steps.Powered
import Steps.Statements

/-! The reverse direction of uniformity. With integer abc, high orders
    suffice simultaneously at every length, including the short lengths. -/

namespace Steps

open Nat

set_option exponentiation.threshold 4096

def OrderSize (K B k : ℕ) : Prop :=
  3 ≤ k ∧ (81^511*K)^3 * B^1024 < (2^k)^1012

theorem saturation_height {m a b k K B : ℕ} (hm : 4 ≤ m) (hf : IntegerABC K)
    (ht : OrderSize K B k) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hw : weight k m a b ≤ B) : top m a b < 2^k := by
  have h := (Four.higher_bound hf hm ha hb hab ht.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 1024))
  exact lt_of_not_ge fun hh => ht.2.not_ge (h.trans' (Nat.pow_le_pow_left hh _))

theorem saturated_runs {k m n N d q : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) (hn : m ≤ n)
    (hx : 0 < N) (hd : 0 < d) (hw : d ≤ window m ^ k) (hq : Missing d q)
    (h : Progression k n N d → top n (N/N.gcd d) (d/N.gcd d) < 2^k) :
    Progression k n N d ↔ Full k d ∧ ∃ u : ℕ, 0 < u ∧ N = u*d ∧ u+n ≤ q := by
  rw [← low_runs hk hm hn hx hd hw hq]
  refine ⟨fun hf => ⟨hf,?_⟩, fun ht => ht.1⟩
  obtain ⟨ha,hb,hab⟩ := normalized_pos hx hd
  have hs := first_cost (by omega) (by omega) hx hd hf hw
  rw [saturated ha (h hf)] at hs
  obtain ⟨hb1,hu⟩ := support_rigidity (hm.trans hn) ha hb hab (hs.trans (window_mono hn))
  unfold ReducedCap top
  rw [hb1,mul_one,sq]
  have := Nat.mul_le_mul_right n (hm.trans hn)
  omega

theorem high_runs {k m n N d q K : ℕ} (hf : IntegerABC K) (hs : OrderSize K (window m) k)
    (hm : 4 ≤ m) (hn : m ≤ n) (hx : 0 < N) (hd : 0 < d) (hw : d ≤ window m ^ k)
    (hq : Missing d q) :
    Progression k n N d ↔ Full k d ∧ ∃ u : ℕ, 0 < u ∧ N = u*d ∧ u+n ≤ q := by
  have hk := hs.1
  obtain ⟨ha,hb,hab⟩ := normalized_pos hx hd
  exact saturated_runs (by omega) hm hn hx hd hw hq (fun h =>
    saturation_height (hm.trans hn) hf hs ha hb hab (first_cost (by omega) (by omega) hx hd h hw))

theorem high_other {k m N d K : ℕ} (hf : IntegerABC K)
    (hs : OrderSize K (secondWindow m) k) (hm : 2^33 ≤ m) (hp : PrimeTest m)
    (hn : 0 < N) (hd : 0 < d) (hw : d ≤ secondWindow m ^ k * 2) :
    Progression k m N d ∧ ¬d ∣ N ↔ OddForm k m N d := by
  have hk := hs.1
  rw [← second_low (by omega : 2 ≤ k) hm hp hn hd hw]
  refine ⟨fun h => ⟨h.1,h.2,?_⟩, fun h => ⟨h.1,h.2.1⟩⟩
  obtain ⟨ha,hb,hab⟩ := normalized_pos hn hd
  have hu := other_cost (by omega) (by omega) hn hd h.1 hw h.2
  have hlt := saturation_height (by omega) hf hs ha hb hab hu
  rw [saturated ha hlt] at hu
  have hv := hu.trans (second_upper hm hp)
  rw [show 16 = 4^2 by decide, ← pow_mul] at hv
  exact (support_cost_cap (by decide : 0 < 2) (by omega) ha hab hv).le

/-- An explicit common length and order rectangle for the two classifications. -/
def lengthCut (K : ℕ) := max (2^192) (4^29 * Diff.cost K ^ 2)
def orderCut (K : ℕ) :=
  3 + (Nat.log 2 ((81^511*K)^3) + 4096*lengthCut K)/1012

lemma above_length {K m : ℕ} (hk : 0 < K) (hf : IntegerABC K) (hm : lengthCut K ≤ m) :
    2^33 ≤ m ∧ Wide m := by
  unfold lengthCut at hm
  refine ⟨by omega, .inr ⟨K,hk,hf,by omega,?_⟩⟩
  refine ((le_max_right _ _).trans hm).trans ?_
  simpa using Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 3)

lemma above_order {K m k B : ℕ} (hm : m ≤ lengthCut K) (hb : B ≤ 16^m)
    (hk : orderCut K ≤ k) : OrderSize K B k := by
  unfold orderCut at hk
  refine ⟨by omega, ?_⟩
  let Z := (81^511*K)^3
  have he : Z < 2^(Nat.log 2 Z + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hu := Nat.pow_le_pow_left hb 1024
  rw [show 16 = 2^4 by decide, ← pow_mul, ← pow_mul] at hu
  have hy := (Nat.mul_le_mul_left Z hu).trans_lt
    (Nat.mul_lt_mul_of_pos_right he (by positivity))
  rw [← pow_add] at hy
  rw [← pow_mul]
  exact hy.trans_le (Nat.pow_le_pow_right (by decide) (by unfold Z; omega))

lemma first_bound (m : ℕ) : window m ≤ 16^m := by
  unfold window
  have ht := Nat.mul_le_mul (primorial_le_4_pow m)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show m/64 ≤ m by omega)).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) m))
  rwa [← mul_pow] at ht

/-- Outside one finite rectangle the entire first classification holds.
    The order threshold also applies at all the short lengths. -/
theorem uniform_runs {k m n N d q K : ℕ} (hk' : 0 < K) (hf : IntegerABC K)
    (hm : 4 ≤ m) (hk : 2 ≤ k) (hor : lengthCut K ≤ m ∨ orderCut K ≤ k)
    (hn : m ≤ n) (hx : 0 < N) (hd : 0 < d) (hw : d ≤ window m ^ k) (hq : Missing d q) :
    Progression k n N d ↔ Full k d ∧ ∃ u : ℕ, 0 < u ∧ N = u*d ∧ u+n ≤ q := by
  rcases le_or_gt (lengthCut K) m with h | h
  · obtain ⟨hu,hw'⟩ := above_length hk' hf h
    exact runs hk (hw'.long hu) hn hx hd hw hq
  exact high_runs hf (above_order h.le (first_bound m) (hor.resolve_left h.not_ge)) hm hn hx hd hw hq

theorem uniform_other {k m N d K : ℕ} (hk' : 0 < K) (hf : IntegerABC K)
    (hm : 2^33 ≤ m) (hk : 2 ≤ k) (hp : PrimeTest m)
    (hor : lengthCut K ≤ m ∨ orderCut K ≤ k)
    (hn : 0 < N) (hd : 0 < d) (hw : d ≤ secondWindow m ^ k * 2) :
    Progression k m N d ∧ ¬d ∣ N ↔ OddForm k m N d := by
  rcases le_or_gt (lengthCut K) m with h | h
  · exact second_all hk hm hp (above_length hk' hf h).2 hn hd hw
  exact high_other hf (above_order h.le (second_upper hm hp) (hor.resolve_left h.not_ge))
    hm hp hn hd hw

theorem uniform_minimum {k m K : ℕ} (hk' : 0 < K) (hf : IntegerABC K) (hm : 4 ≤ m)
    (hk : 2 ≤ k) (hor : lengthCut K ≤ m ∨ orderCut K ≤ k) :
    IsLeast {d : ℕ | Fits k m d} (primorial m ^ k) := by
  refine ⟨(low_minimum hk hm).1.fits, ?_⟩
  rintro d h
  rcases le_or_gt d (window m ^ k) with hw | hw
  · obtain ⟨hd,N,hn,ht⟩ := (show Fits k m d from h)
    obtain ⟨q,hq,_⟩ := missing_exists hd
    exact (low_minimum hk hm).2 ⟨hd,N,hn,(low_runs hk hm le_rfl hn hd hw hq).mpr
      ((uniform_runs hk' hf hm hk hor le_rfl hn hd hw hq).mp ht)⟩
  exact (window_start _ _).trans hw.le

theorem uniform_second {k m K : ℕ} (hk' : 0 < K) (hf : IntegerABC K)
    (hm : 2^33 ≤ m) (hk : 2 ≤ k) (hp : PrimeTest m) (hor : lengthCut K ≤ m ∨ orderCut K ≤ k) :
    IsLeast {d : ℕ | Nondiv k m d} (oddScale m k * 2) := by
  obtain ⟨hd,N,hn,ht,hnd,_⟩ := (second_minimum_low hk hm hp).1
  refine ⟨⟨hd,N,hn,ht,hnd⟩, ?_⟩
  rintro d ⟨hd',x,hx,ht',hnd'⟩
  rcases le_or_gt d (secondWindow m ^ k * 2) with hw | hw
  · have hr := (uniform_other hk' hf hm hk hp hor hx hd' hw).mp ⟨ht',hnd'⟩
    exact (second_minimum_low hk hm hp).2 ⟨hd',x,hx,(second_low hk hm hp hx hd' hw).mpr hr⟩
  exact (second_in_window _ _).trans hw.le

private lemma rectangle {B C : ℕ} {P : ℕ × ℕ → Prop}
    (h : ∀ z, P z → ¬(B ≤ z.1 ∨ C ≤ z.2)) : {z | P z}.Finite := by
  apply (Finset.finite_toSet ((Finset.range B).product (Finset.range C))).subset
  intro z hz
  have hh := h z hz
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt_of_not_ge fun hl => hh (.inl hl)),
    Finset.mem_range.mpr (lt_of_not_ge fun hl => hh (.inr hl))⟩

/-- In particular, the only possible exceptions in the (length, order)
    plane lie in a bounded rectangle. -/
theorem finite_exceptions {K : ℕ} (hk' : 0 < K) (hf : IntegerABC K) :
    {z : ℕ × ℕ | 4 ≤ z.1 ∧ 2 ≤ z.2 ∧
      ¬IsLeast {d : ℕ | Fits z.2 z.1 d} (primorial z.1 ^ z.2)}.Finite := by
  apply rectangle (B := lengthCut K) (C := orderCut K)
  rintro ⟨m,k⟩ ⟨hm,hk,he⟩ hh
  exact he (uniform_minimum hk' hf hm hk hh)

end Steps
