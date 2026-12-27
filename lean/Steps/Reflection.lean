import Steps.Obstruction

/-! Pairing opposite indices when the primitive start is at least the length. -/

namespace Steps

open Nat Finset

private lemma pair_lower {a i j : ℕ} (h : i + j ≤ a) (b : ℕ) :
    i * (b + 2) * (j * (b + 2)) ≤ (a + i * b) * (a + j * b) := by
  have h' : 2 * i * j ≤ i * i + j * j := by
    rcases le_total i j with hij | hij
    · nlinarith [Nat.mul_le_mul_right (j - i) hij, Nat.sub_add_cancel hij]
    · nlinarith [Nat.mul_le_mul_right (i - j) hij, Nat.sub_add_cancel hij]
  refine le_trans ?_ (Nat.mul_le_mul (Nat.add_le_add_right h (i * b))
    (Nat.add_le_add_right h (j * b)))
  nlinarith only [Nat.mul_le_mul_right (b + 1) h']

theorem reflected_product {a n : ℕ} (ha : n + 1 ≤ a) (b : ℕ) :
    n.factorial * (b + 2) ^ n ≤ ∏ i ∈ range (n + 1), (a + i * b) := by
  let f := fun i : ℕ => (i + 1) * (b + 2)
  let g := fun i : ℕ => a + (i + 1) * b
  have h : (∏ i ∈ range n, f i) ≤ ∏ i ∈ range n, g i := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [sq, sq]
    calc
      _ = (∏ i ∈ range n, f i) * ∏ i ∈ range n, f (n - 1 - i) := by
        rw [prod_range_reflect]
      _ ≤ (∏ i ∈ range n, g i) * ∏ i ∈ range n, g (n - 1 - i) := by
        rw [← prod_mul_distrib, ← prod_mul_distrib]
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i hi
        have := mem_range.mp hi
        exact pair_lower (i := i + 1) (j := n - 1 - i + 1) (by omega) b
      _ = _ := by rw [prod_range_reflect]
  rw [prod_range_succ']
  refine le_trans ?_ (h.trans (Nat.le_mul_of_pos_right _ (by simp; omega)))
  dsimp [f]
  rw [prod_mul_distrib, prod_const, card_range, Nat.factorial_eq_prod_range_add_one]

def layers (n p : ℕ) : ℕ := n / p + n / p ^ 2 + n / p ^ 3 + n / p ^ 4 + n / p ^ 5

theorem slope_factor {a b n M p : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (hM : 0 < M) (hd : ∀ i < n + 1, a + i * b ∣ M) (hp : p.Prime) (hpb : p ∣ b) :
    b ^ n * p ^ layers n p ≤ M := by
  apply slope_lower ha hab hM hd (factorial_layers hp n)
  intro i
  have h := ((Nat.coprime_add_mul_right_left a b i).mpr hab).symm
  exact (Nat.Coprime.coprime_dvd_left hpb h).pow_left _

theorem reflected_factor {a b n M : ℕ} (ha : n + 1 ≤ a) (hab : a.Coprime b)
    (hM : 0 < M) (hd : ∀ i < n + 1, a + i * b ∣ M) (hb : b.Prime) :
    (b + 2) ^ n * b ^ layers n b ≤ M :=
  slope_from_product (by omega) hab hM hd (factorial_layers hb n)
    (fun i => ((Nat.coprime_add_mul_right_left a b i).mpr hab).symm.pow_left _)
    (reflected_product ha b)

end Steps
