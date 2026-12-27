import Steps.Cubic
import Steps.RootBudget

/-! Full cubic heights and an additional logarithmic factor. -/

namespace Steps

open Nat Finset
open scoped Classical

lemma scale_length {L m : ℕ} (hL : 0 < L) (hm : 2 ^ (192 * L) ≤ m) : 2 ^ 192 ≤ m :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 192 ≤ 192 * L)).trans hm

lemma scaled_size {m L S B H e : ℕ} (hL : 0 < L) (hm : 2 ^ (192 * L) ≤ m)
    (hw : S ≤ (4 ^ (2 * L)) ^ m) (hb : B ≤ 4 ^ (4 * L * m)) (ht : H ≤ m ^ 4) (he : 8 * e ≤ m) :
    S * B ^ 8 * H ^ e < m ^ (m - 1) := by
  have hm' := scale_length hL hm
  have hu : S * B ^ 8 ≤ 2 ^ (72 * L * m) := by
    refine (Nat.mul_le_mul (hw) (Nat.pow_le_pow_left hb 8)).trans ?_
    rw [show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    -- The two exponents sum to 68 * L * m.
    nlinarith [Nat.zero_le (L*m)]
  have hv : (2 ^ (72 * L * m)) ^ 8 ≤ m ^ (3 * m) := by
    rw [← pow_mul, show 72 * L * m * 8 = 192 * L * (3 * m) by ring, pow_mul]
    exact Nat.pow_le_pow_left hm _
  by_contra! hf
  have hh := Nat.pow_le_pow_left (hf.trans (Nat.mul_le_mul hu (Nat.pow_le_pow_left ht e))) 8
  rw [mul_pow] at hh
  have hg := hh.trans (Nat.mul_le_mul_right _ hv)
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add] at hg
  have := (Nat.pow_le_pow_iff_right (show 1 < m by omega)).mp hg
  omega

theorem scaled_cap {m a b S L : ℕ} (hL : 0 < L) (hm : 2 ^ (192 * L) ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ (4 ^ (2 * L)) ^ m) (hs : Covers m a b S)
    (ht : top m a b ≤ L ^ 2 * m ^ 3) : top m a b ≤ m ^ 2 := by
  let H := top m a b
  let R := 4 * L * m
  let E := largeRoots m R a b
  have hm' := scale_length hL hm
  have hR : m ≤ R := Nat.le_mul_of_pos_left _ (by omega)
  have hL' : L ^ 2 ≤ m :=
    ((Nat.pow_le_pow_right hL (by decide : 2 ≤ 4)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2 ^ 160))).trans (scale_bound hL hm)
  have hh : H ≤ m ^ 4 :=
    ht.trans ((Nat.mul_le_mul_right _ hL').trans_eq (pow_succ' m 3).symm)
  have he := sparse_roots hL hm hb hab ht
  obtain ⟨B, hB, hu, hv⟩ := small_carrier R
  let Z := ∏ i ∈ E, (a + i * b)
  have hz : 0 < Z := prod_pos (fun i _ => by omega)
  have hZ : Z ≤ H ^ E.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun _ hi => term_le (mem_range.mp (mem_filter.mp hi).1))
  have hcost := (Nat.mul_le_mul_left (S * B ^ 8) hZ).trans_lt
    (scaled_size hL hm hw hu hh he)
  have hpos := Nat.mul_pos (Nat.mul_pos hS (Nat.pow_pos hB : 0 < B ^ 8)) hz
  by_contra! hbad
  have hc : m * (m - 1) ≤ top m a b :=
    (Nat.mul_le_mul_left m (Nat.sub_le _ _)).trans (by rw [← sq]; exact hbad.le)
  have hd := root_carrier ha hv hs (hh.trans (Nat.pow_le_pow_left hR _))
  exact hcost.not_ge (chord_lower (by omega) ha hab hpos hd hc)

theorem logarithmic_cap {m a b S L : ℕ} (hL : 0 < L) (hm : 2 ^ (192 * L) ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ 16 ^ m) (hs : Covers m a b S)
    (ht : top m a b ≤ L ^ 2 * m ^ 3) : top m a b ≤ m ^ 2 :=
  scaled_cap hL hm ha hb hab hS (hw.trans (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 2 ≤ 2*L)) _)) hs ht

theorem logarithmic_rigidity {m a b S L : ℕ} (hL : 0 < L) (hm : 2 ^ (192 * L) ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hS : 0 < S) (hw : S ≤ window m) (hs : Covers m a b S)
    (ht : top m a b ≤ L ^ 2 * m ^ 3) : b = 1 ∧ a ≤ m := by
  apply low_rigidity (le_trans (by decide) (scale_length hL hm)) ha hb hab hS hw hs
  have hh : S ≤ 16 ^ m :=
    (hw.trans (window_upper (le_trans (by decide) (scale_length hL hm)))).trans
      (Nat.pow_le_pow_left (by decide) _)
  exact logarithmic_cap hL hm ha hb hab hS hh hs ht

def CubicCap (L m N d : ℕ) : Prop :=
  top m (N / N.gcd d) (d / N.gcd d) ≤ L ^ 2 * m ^ 3

theorem logarithmic_band {k m N d L : ℕ} (hk : 2 ≤ k) (hL : 0 < L)
    (hm : 2 ^ (192 * L) ≤ m) (hn : 0 < N) (hd : 0 < d)
    (hw : d ≤ window m ^ k) (ht : CubicCap L m N d) :
    Progression k m N d ↔ Normal k m N d := by
  have := scale_length hL hm
  apply assemble hk (by omega) hn hd hw
  intro a b S ha hb hab hS hsw hs e f
  exact logarithmic_rigidity hL hm ha hb hab hS hsw hs (by rw [e, f]; exact ht)

end Steps
