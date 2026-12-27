import Steps.Obstruction

/-! A fixed marked line suffices even as the length tends to infinity. -/

namespace Steps

open Finset Nat

private lemma block_rad {r x y S H : ℕ} (hx : 0 < x) (hs : Covers r x y S)
    (hh : ∀ j < r, x + j * y ≤ H) :
    rad (∏ j ∈ range r, (x + j * y)) ^ 2 ≤
    H ^ r * ∏ j ∈ range r, (x + j * y).gcd S := by
  let f := fun j => x + j * y
  have hp : ∀ j : ℕ, 0 < f j := fun j => by dsimp [f]; omega
  have hr := Nat.le_of_dvd (prod_pos (s := range r) (fun j _ => rad_pos (f j)))
    (rad_dvd_prod_rad f)
  calc
    _ ≤ (∏ j ∈ range r, rad (f j)) ^ 2 := Nat.pow_le_pow_left hr _
    _ = ∏ j ∈ range r, (rad (f j)) ^ 2 := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ j ∈ range r, (H * (f j).gcd S) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro j hj
      have hj' := mem_range.mp hj
      exact (Nat.le_of_dvd (Nat.mul_pos (hp j) (Nat.gcd_pos_of_pos_left S (hp j)))
        (rad_sq (hs j hj'))).trans (Nat.mul_le_mul_right _ (hh j hj'))
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range]

theorem block_gain {r u e C x y S : ℕ} (hf : Marked r u C)
    (he : 2 * u = r + e) (hy : 0 < y) (hl : y ≤ x) (hxy : x.Coprime y)
    (hs : Covers r x y S) :
    top r x y ^ e ≤ C ^ 2 * ∏ j ∈ range r, (x + j * y).gcd S := by
  let T := top r x y
  let R := rad (∏ j ∈ range r, (x + j * y))
  let G := ∏ j ∈ range r, (x + j * y).gcd S
  have ht (j : ℕ) (hj : j < r) : x + j * y ≤ T :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (show j ≤ r - 1 by omega)) _
  have hp : 0 < T := by unfold T top; omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hp : 0 < T ^ r)
  calc
    _ = (T ^ u) ^ 2 := by rw [← pow_add, ← pow_mul, mul_comm u, he]
    _ ≤ (C * R) ^ 2 := Nat.pow_le_pow_left (hf x y hy hl hxy) _
    _ = C ^ 2 * R ^ 2 := mul_pow _ _ _
    _ ≤ C ^ 2 * (T ^ r * G) := Nat.mul_le_mul_left _ (block_rad (by omega) hs ht)
    _ = _ := by rw [mul_left_comm]

private lemma tiled {z x : ℕ → ℕ} {r e q s A : ℕ}
    (h : ∀ j < q, x j ^ e ≤ A * ∏ i ∈ range r, z (s + r * j + i)) :
    (∏ j ∈ range q, x j) ^ e ≤ A ^ q * ∏ i ∈ range (r * q), z (s + i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have ht := Nat.mul_le_mul (ih fun j hj => h _ (by omega)) (h q (by omega))
    rw [prod_range_succ, mul_pow, pow_succ, Nat.mul_succ, prod_range_add, mul_mul_mul_comm]
    simpa only [add_assoc] using ht

lemma factorial_floor (q : ℕ) : (q + 1) ^ q ≤ q.factorial * 4 ^ q := by
  calc
    _ = ∏ _i ∈ range q, (q + 1) := by rw [prod_const, card_range]
    _ ≤ ∏ i ∈ range q, (q + 1 + i) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.le_add_right _ _)
    _ = q.factorial * Nat.centralBinom q := central_product q
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [Nat.centralBinom, show 4 = 2 ^ 2 by decide, ← pow_mul]
      exact Nat.choose_le_two_pow _ _)

/-- Lower bound for the product of the block endpoints. -/
lemma end_product {q H : ℕ} {x : ℕ → ℕ}
    (h : ∀ j < q, (j + 1) * H ≤ (q + 1) * x j) :
    H ^ q ≤ 4 ^ q * ∏ j ∈ range q, x j := by
  apply Nat.le_of_mul_le_mul_left _ q.factorial_pos
  calc
    _ = ∏ j ∈ range q, ((j + 1) * H) := by
      rw [Nat.factorial_eq_prod_range_add_one, prod_mul_distrib, prod_const, card_range]
    _ ≤ ∏ j ∈ range q, ((q + 1) * x j) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j hj => h j (mem_range.mp hj))
    _ = (q + 1) ^ q * ∏ j ∈ range q, x j := by rw [prod_mul_distrib, prod_const, card_range]
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (factorial_floor q)

theorem height_budget {r u e C q m a b S : ℕ} (hf : Marked r u C)
    (he : 2 * u = r + e) (hr : 0 < r) (hq : r * q < m) (hq' : m ≤ r * (q + 1))
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hS : 0 < S) (hs : Covers m a b S) :
    top m a b ^ (e * q) ≤ (4 ^ e * C ^ 2) ^ q * ((m - 1).factorial * S) := by
  let s := m - r * q
  let z := fun i => (a + i * b).gcd S
  let H := top m a b
  let x := fun j => top r (a + (s + r * j) * b) b
  have heq : s + r * q = m := by dsimp [s]; omega
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have localBound (j : ℕ) (hj : j < q) :
      x j ^ e ≤ C ^ 2 * ∏ i ∈ range r, z (s + r * j + i) := by
    let v := s + r * j
    have hl : b ≤ a + v * b :=
      (Nat.le_mul_of_pos_left b (show 0 < v by dsimp [v]; omega)).trans (Nat.le_add_left _ _)
    have hv : v + r ≤ m := by
      have hh := Nat.mul_le_mul_left r hj
      change r * (j + 1) ≤ _ at hh
      rw [Nat.mul_succ] at hh
      dsimp [v]
      omega
    have hcs : Covers r (a + v * b) b S := by
      intro i hi
      rw [add_assoc, ← add_mul]
      exact hs (v + i) (by omega)
    have ht := block_gain hf he hb hl ((Nat.coprime_add_mul_right_left _ _ _).mpr hab) hcs
    simpa only [z, x, v, add_mul, add_assoc] using ht
  have hprod : H ^ q ≤ 4 ^ q * ∏ j ∈ range q, x j := by
    apply end_product
    intro j hj
    have hv : r * (j + 1) ≤ s + r * j + (r - 1) := by rw [Nat.mul_succ]; omega
    have hw : (j + 1) * (m - 1) ≤ (q + 1) * (s + r * j + (r - 1)) := by
      calc
        _ ≤ (j + 1) * (r * (q + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = (q + 1) * (r * (j + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hv
    dsimp [H, x, top]
    rw [add_assoc a, ← add_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc (q + 1) _ b]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hw)
  have hG : (∏ i ∈ range (r * q), z (s + i)) ≤ (m - 1).factorial * S := by
    have ht := product_budget hab ha (m - 1) z
      (fun _ _ => Nat.gcd_dvd_left _ _) (fun _ _ => Nat.gcd_dvd_right _ _)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at ht
    refine le_trans ?_ (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) hS) ht)
    have hz : 0 < ∏ i ∈ range s, z i :=
      prod_pos fun i _ => Nat.gcd_pos_of_pos_left S (by omega)
    have hi := Nat.le_mul_of_pos_left (∏ i ∈ range (r * q), z (s + i)) hz
    rwa [← Finset.prod_range_add, heq] at hi
  calc
    _ = (H ^ q) ^ e := by rw [← pow_mul, mul_comm q]
    _ ≤ (4 ^ q * ∏ j ∈ range q, x j) ^ e := Nat.pow_le_pow_left hprod _
    _ = (4 ^ e) ^ q * (∏ j ∈ range q, x j) ^ e := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q e]
    _ ≤ (4 ^ e) ^ q * ((C ^ 2) ^ q * ((m - 1).factorial * S)) :=
      Nat.mul_le_mul_left _ ((tiled localBound).trans (Nat.mul_le_mul_left _ hG))
    _ = _ := by rw [mul_pow, mul_assoc]

end Steps
