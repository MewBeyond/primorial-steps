import Steps.Primorial
import Mathlib.Data.Nat.Factorial.BigOperators

/-! A common multiple that is too small forces a short unit-step interval. -/

namespace Steps

open Finset Nat

lemma factorial_layers {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p ^ (n / p + n / p ^ 2 + n / p ^ 3 + n / p ^ 4 + n / p ^ 5) ∣ n.factorial := by
  rw [hp.pow_dvd_iff_le_factorization n.factorial_ne_zero,
    Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 6 by omega)]
  have h : Ico 1 6 ⊆ Ico 1 (Nat.log p n + 6) := by
    intro i hi
    simp only [mem_Ico] at *
    omega
  calc
    _ = ∑ i ∈ Ico 1 6, n / p ^ i := by
      rw [show Ico 1 6 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
      simp [add_assoc]
    _ ≤ _ := Finset.sum_le_sum_of_subset h

private lemma base_lower (n a b : ℕ) (ha : 0 < a) :
    n.factorial * b ^ n ≤ ∏ i ∈ range (n + 1), (a + i * b) := by
  rw [prod_range_succ']
  calc
    _ = ∏ i ∈ range n, ((i + 1) * b) := by
      rw [Nat.factorial_eq_prod_range_add_one, prod_mul_distrib, prod_const, card_range]
    _ ≤ ∏ i ∈ range n, (a + (i + 1) * b) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_add_left _ _)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by simpa using ha)

lemma slope_from_product {n a b M L c : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (hM : 0 < M) (hd : ∀ i < n + 1, a + i * b ∣ M) (hl : L ∣ n.factorial)
    (hc : ∀ i : ℕ, L.Coprime (a + i * b))
    (hbase : n.factorial * c ^ n ≤ ∏ i ∈ range (n + 1), (a + i * b)) : c ^ n * L ≤ M := by
  have hbudget := product_budget hab ha n (fun i => a + i * b) (fun _ _ => dvd_refl _)
    (fun i hi => hd i (by omega))
  have hd' := (Nat.Coprime.prod_right (t := range (n + 1))
    (fun i _ => hc i)).symm.mul_dvd_of_dvd_of_dvd hbudget (dvd_mul_of_dvd_left hl M)
  apply Nat.le_of_mul_le_mul_left _ n.factorial_pos
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ hbase).trans
    (Nat.le_of_dvd (Nat.mul_pos n.factorial_pos hM) hd')

lemma slope_lower {n a b M L : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (hM : 0 < M) (hd : ∀ i < n + 1, a + i * b ∣ M) (hl : L ∣ n.factorial)
    (hc : ∀ i : ℕ, L.Coprime (a + i * b)) : b ^ n * L ≤ M :=
  slope_from_product ha hab hM hd hl hc (base_lower n a b ha)

/-- Five binary layers of the factorial, on top of the slope bound. -/
def gain (n : ℕ) : ℕ := n + n / 2 + n / 4 + n / 8 + n / 16 + n / 32

lemma gain_mono {n m : ℕ} (h : n ≤ m) : gain n ≤ gain m := by
  unfold gain
  omega

lemma gain_ub (n : ℕ) : 32 * gain n ≤ 63 * n := by
  unfold gain
  linarith only [Nat.div_mul_le_self n 2, Nat.div_mul_le_self n 4, Nat.div_mul_le_self n 8,
    Nat.div_mul_le_self n 16, Nat.div_mul_le_self n 32]

lemma gain_lb (n : ℕ) : 63 * n ≤ 32 * gain n + 129 := by
  unfold gain
  linarith only [Nat.div_add_mod n 2, Nat.div_add_mod n 4, Nat.div_add_mod n 8,
    Nat.div_add_mod n 16, Nat.div_add_mod n 32, Nat.mod_lt n (by decide : 0 < 2),
    Nat.mod_lt n (by decide : 0 < 4), Nat.mod_lt n (by decide : 0 < 8),
    Nat.mod_lt n (by decide : 0 < 16), Nat.mod_lt n (by decide : 0 < 32)]

private lemma slope_ge_two {n a b M : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (hM : 0 < M) (hd : ∀ i < n + 1, a + i * b ∣ M) (hb : 2 ≤ b) :
    2 ^ gain n ≤ M := by
  rcases eq_or_lt_of_le hb with h2 | h2
  · subst b
    have h := slope_lower ha hab hM hd (factorial_layers Nat.prime_two n)
      (fun i => ((Nat.coprime_add_mul_right_left a 2 i).mpr hab).symm.pow_left _)
    rw [← pow_add] at h
    simpa [gain, add_assoc] using h
  rcases eq_or_lt_of_le (show 3 ≤ b by omega) with h3 | h3
  · subst b
    have h := slope_lower ha hab hM hd (factorial_layers Nat.prime_three n)
      (fun i => ((Nat.coprime_add_mul_right_left a 3 i).mpr hab).symm.pow_left _)
    rw [← pow_add] at h
    apply le_trans _ h
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, mul_comm (n + _) 2, pow_mul 3]
    refine le_trans ?_ (Nat.pow_le_pow_left (show (2 : ℕ) ^ 3 ≤ 3 ^ 2 by decide) _)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hu := gain_ub n
    have hv : gain n * 2 ≤ 3 * (n + n / 3) := by
      by_cases hz : n = 0
      · subst n; decide
      have ht : gain n < 2 * n := by omega
      omega
    exact hv.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
  have h := slope_lower ha hab hM hd (one_dvd _) (fun _ => Nat.coprime_one_left _)
  rw [mul_one] at h
  exact le_trans (Nat.pow_le_pow_right (by decide) (show gain n ≤ 2 * n by have := gain_ub n; omega))
    (by rw [pow_mul]; exact (Nat.pow_le_pow_left (by omega) _).trans h)

lemma central_product (m : ℕ) :
    (∏ i ∈ range m, (m + 1 + i)) = m.factorial * Nat.centralBinom m := by
  rw [← Nat.ascFactorial_eq_prod_range]
  apply Nat.eq_of_mul_eq_mul_left m.factorial_pos
  rw [Nat.factorial_mul_ascFactorial, Nat.centralBinom, two_mul]
  exact (Nat.add_choose_mul_factorial_mul_factorial m m).symm.trans (by ring)

private lemma start_lower {m a b M : ℕ} (hm : 4 ≤ m) (ha : m < a) (hb : 0 < b)
    (hab : a.Coprime b) (hM : 0 < M) (hd : ∀ i < m, a + i * b ∣ M) :
    4 ^ m < M := by
  have h := product_budget hab (show 0 < a by omega) (m - 1) (fun i => a + i * b)
    (fun _ _ => dvd_refl _) (fun i hi => hd i (by omega))
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at h
  refine (Nat.four_pow_lt_mul_centralBinom m hm).trans_le ?_
  apply Nat.le_of_mul_le_mul_left _ (m - 1).factorial_pos
  calc
    _ = m.factorial * Nat.centralBinom m := by
      have e : m.factorial = m * (m - 1).factorial := by
        conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), factorial_succ]
        rw [Nat.sub_add_cancel (show 1 ≤ m by omega)]
      rw [e]
      ring
    _ = _ := (central_product m).symm
    _ ≤ ∏ i ∈ range m, (a + i * b) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun i _ => Nat.add_le_add ha (Nat.le_mul_of_pos_right i hb))
    _ ≤ _ := Nat.le_of_dvd (Nat.mul_pos (m - 1).factorial_pos hM) h

lemma gain_lower {m a b M : ℕ} (hm : 4 ≤ m) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hM : 0 < M) (hd : ∀ i < m, a + i * b ∣ M) (bad : ¬(b = 1 ∧ a ≤ m)) :
    2 ^ gain (m - 1) ≤ M := by
  by_cases hb2 : 2 ≤ b
  · exact slope_ge_two ha hab hM (fun i hi => hd _ (by omega)) hb2
  have h := start_lower hm (show m < a by omega) hb hab hM hd
  apply le_trans _ h.le
  rw [show 4 = 2 ^ 2 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := gain_ub (m - 1); omega)

/-- Scale-free lower bound from the chord through the origin and the last term. -/
lemma chord_lower {m a b M c : ℕ} (hm : 2 ≤ m) (ha : 0 < a) (hab : a.Coprime b)
    (hM : 0 < M) (hd : ∀ i < m, a + i * b ∣ M) (hc : c * (m - 1) ≤ top m a b) :
    c ^ (m - 1) ≤ M := by
  let n := m - 1
  have hn : 0 < n := by dsimp [n]; omega
  have he : n + 1 = m := by dsimp [n]; omega
  have aux (i : ℕ) (hi : i ≤ n) : i * c ≤ a + i * b := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ = i * (c * n) := by ring
      _ ≤ i * (a + n * b) := Nat.mul_le_mul_left _ hc
      _ = i * a + n * (i * b) := by ring
      _ ≤ _ := by rw [mul_add n a]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _
  have h := product_budget hab ha n (fun i => a + i * b) (fun _ _ => dvd_refl _)
    (fun i hi => hd i (by omega))
  apply Nat.le_of_mul_le_mul_left _ n.factorial_pos
  refine le_trans ?_ (Nat.le_of_dvd (Nat.mul_pos n.factorial_pos hM) h)
  rw [prod_range_succ']
  calc
    _ = ∏ i ∈ range n, ((i + 1) * c) := by
      rw [Nat.factorial_eq_prod_range_add_one, prod_mul_distrib, prod_const, card_range]
    _ ≤ ∏ i ∈ range n, (a + (i + 1) * b) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => aux _ (mem_range.mp hi))
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by simpa using ha)

end Steps
