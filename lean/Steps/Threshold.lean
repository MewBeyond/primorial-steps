import Steps.Blocks

/-! Turning a single fixed-height estimate into a quadratic height bound. -/

namespace Steps

open Nat

lemma window_upper {m : ℕ} (hm : 64 ≤ m) : window m ≤ 4 ^ m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  rw [window, mul_pow, ← pow_mul, show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]
  refine (Nat.mul_le_mul_right _ (primorial_bound m)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma global_height_cost {r u e C m a b S v : ℕ} (hf : Marked r u C)
    (he : 2 * u = r + e)
    (hr : 0 < r) (hm : 0 < m) (hl : r ^ 2 < m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ (4 ^ v) ^ m) (hs : Covers m a b S) :
    top m a b ^ e ≤ m ^ (r + 1) * (4 ^ (e + v * (r + 1)) * C ^ 2) := by
  have hv : 0 < 4 ^ v := by positivity
  let q := (m - 1) / r
  have hq : r ≤ q := (Nat.le_div_iff_mul_le hr).mpr (by rw [sq] at hl; omega)
  have hq1 : r * q < m := by
    have ht := Nat.mul_div_le (m - 1) r
    dsimp [q]
    omega
  have hq2 : m ≤ r * (q + 1) := by
    have hh := Nat.div_add_mod (m - 1) r
    have hh' := Nat.mod_lt (m - 1) hr
    rw [Nat.mul_succ]
    dsimp [q]
    omega
  have hq3 : m ≤ (r + 1) * q := by rw [Nat.mul_succ] at hq2; rw [Nat.succ_mul]; omega
  have hc := height_budget hf he hr hq1 hq2 ha hb hab hS hs
  have hfac : (m - 1).factorial ≤ m ^ m :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (Nat.sub_le m 1) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)))
  have hu : (m - 1).factorial * S ≤ ((4 ^ v * m) ^ (r + 1)) ^ q := by
    have h := Nat.mul_le_mul hfac hw
    rw [← mul_pow, mul_comm m] at h
    rw [← pow_mul]
    exact h.trans (Nat.pow_le_pow_right (Nat.mul_pos hv hm) hq3)
  apply (Nat.pow_le_pow_iff_left (by omega : q ≠ 0)).mp
  rw [← pow_mul]
  refine hc.trans ((Nat.mul_le_mul_left _ hu).trans ?_)
  rw [← mul_pow, mul_pow (4 ^ v) m, pow_add 4 e, pow_mul 4 v]
  exact le_of_eq (congrArg (fun a : ℕ => a ^ q) (by ring))

lemma height_cost {r u e C m a b S : ℕ} (hf : Marked r u C)
    (he : 2 * u = r + e)
    (hr : 0 < r) (hm : 64 ≤ m) (hl : r ^ 2 < m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ window m) (hs : Covers m a b S) :
    top m a b ^ e ≤ m ^ (r + 1) * (4 ^ (e + r + 1) * C ^ 2) := by
  simpa only [pow_one, one_mul, add_assoc] using
    global_height_cost (v := 1) hf he hr (by omega) hl ha hb hab hS
      (by simpa using hw.trans (window_upper hm)) hs

lemma height_cut {r u e v C m a b S : ℕ} (hf : Marked r u C)
    (he : 2 * u = r + e) (hv : r + 1 + v = 2 * e)
    (hr : 0 < r) (hm : 64 ≤ m) (hl : r ^ 2 < m)
    (hC : 4 ^ (e + r + 1) * C ^ 2 ≤ m ^ v)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ window m) (hs : Covers m a b S) :
    top m a b ≤ m ^ 2 := by
  have hc := height_cost hf he hr hm hl ha hb hab hS hw hs
  apply (Nat.pow_le_pow_iff_left (by omega : e ≠ 0)).mp
  refine hc.trans ((Nat.mul_le_mul_left _ hC).trans ?_)
  rw [← pow_add, hv, pow_mul]

theorem height_cap {C m a b S : ℕ} (hf : Split32 C)
    (hm : 1025 ≤ m) (hC : 4 ^ 59 * C ^ 2 ≤ m ^ 19)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ window m) (hs : Covers m a b S) : top m a b ≤ m ^ 2 :=
  height_cut (r := 32) (u := 29) (e := 26) (v := 19) hf (by decide) (by decide)
    (by decide) (by omega) hm hC ha hb hab hS hw hs

/-- Convert a bound in terms of the first entry, with the constant shown explicitly. -/
theorem from_first {C : ℕ} (hf : ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y →
    x ^ 29 ≤ C * rad (∏ j ∈ Finset.range 32, (x + j * y))) :
    Split32 (32 ^ 29 * C) := by
  intro x y hy hl hxy
  have hh : top 32 x y ≤ 32 * x := by unfold top; omega
  have ht := Nat.pow_le_pow_left hh 29
  rw [mul_pow] at ht
  rw [mul_assoc]
  exact ht.trans (Nat.mul_le_mul_left _ (hf x y (by omega) hy hxy))

end Steps
