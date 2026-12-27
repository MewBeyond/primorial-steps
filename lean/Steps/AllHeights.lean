import Steps.Moving

/-! Uniform control of arbitrary fixed exponential scales. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

open Filter

def Input : Prop :=
  (∃ C : ℕ, 0 < C ∧ Split32 C) ∨ (∃ K : ℕ, 0 < K ∧ IntegerABC K)

theorem eventual_cap {v : ℕ} (hv : 0 < v) (h : Input) :
    ∀ᶠ m : ℕ in atTop, ∀ a b S : ℕ, 0 < a → 0 < b → a.Coprime b →
      0 < S → S ≤ (4^v)^m → Covers m a b S → top m a b ≤ m^2 := by
  rcases h with ⟨C,_,hf⟩ | ⟨K,hk,hf⟩
  · filter_upwards [eventually_ge_atTop 1025,
      eventually_ge_atTop (4^(26+v*33)*C^2)] with m hm hC a b S ha hb hab hS hw hs
    have ht : top m a b ^ 26 ≤ m^33 * (4^(26+v*33)*C^2) :=
      global_height_cost (v := v) (e := 26) hf (by decide) (by decide) (by omega)
        (by norm_num; omega) ha hb hab hS hw hs
    have hc : 4^(26+v*33)*C^2 ≤ m^19 := hC.trans
      (by simpa using Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 19))
    apply (Nat.pow_le_pow_iff_left (by decide : 26 ≠ 0)).mp
    refine ht.trans ((Nat.mul_le_mul_left _ hc).trans ?_)
    rw [← pow_add, ← pow_mul]
  filter_upwards [eventually_ge_atTop 122, eventually_ge_atTop (2^(192*v)),
    eventually_ge_atTop (4^(5+v*12)*Diff.cost K^2)] with m hm hl hK a b S ha hb hab hS hw hs
  have ht : top m a b ^ 5 ≤ m^12 * (4^(5+v*12)*Diff.cost K^2) :=
    global_height_cost (v := v) (e := 5) (Diff.marked11 hk hf) (by decide) (by decide)
      (by omega) (by norm_num; omega) ha hb hab hS hw hs
  have hc : 4^(5+v*12)*Diff.cost K^2 ≤ m^3 := hK.trans
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 3))
  apply scaled_cap hv hl ha hb hab hS (hw.trans (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide) (by omega : v ≤ 2*v)) _)) hs
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.pow_pos hv : 0 < v^2))
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  refine ht.trans ((Nat.mul_le_mul_left _ hc).trans ?_)
  rw [← pow_add, ← pow_mul]

def factor (v : ℕ) := (4^v*16)^2

lemma factor_pos (v : ℕ) : 0 < factor v := by unfold factor; positivity

lemma linear_cap {v m a b S B : ℕ} (hm : 8 ≤ m) (ha : 0 < a)
    (hc : a.Coprime b) (hS : 0 < S) (hw : S ≤ (4^v)^m) (hB : 0 < B)
    (hd : ∀ i < m, a+i*b ∣ S*B^2) (hu : B ≤ 4^m) :
    top m a b < factor v * (m-1) := by
  have hh : S*B^2 ≤ (4^v*16)^m := by
    refine (Nat.mul_le_mul hw (Nat.pow_le_pow_left hu _)).trans_eq ?_
    rw [mul_pow, pow_right_comm 4 m 2]
    rfl
  by_contra! he
  have hl := (chord_lower (by omega) ha hc (Nat.mul_pos hS (Nat.pow_pos hB)) hd he).trans hh
  rw [factor, ← pow_mul] at hl
  have hbase : 1 < 4^v*16 := by
    have : 0 < (4:ℕ)^v := by positivity
    omega
  have := (Nat.pow_le_pow_iff_right hbase).mp hl
  omega

end Steps.Slope
