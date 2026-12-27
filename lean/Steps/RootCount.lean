import Steps.Twins

/-! A square-root split for repeated cofactors, uniform in the step. -/

namespace Steps

open Nat Finset
open scoped Classical

private theorem first_count {a b R m : ℕ} (hb : 0 < b) (hR : 0 < R)
    {E : Finset ℕ} {t x : ℕ → ℕ}
    (h : ∀ i ∈ E, i < m ∧ 0 < t i ∧ R < x i ∧ a + i * b = t i * x i ^ 2)
    (hf : ∀ i ∈ E, x i = anchor a b (t i)) :
    E.card ≤ top m a b / R ^ 2 := by
  let f := fun i => t i - 1
  have hmap : Set.MapsTo f (↑E) (↑(range (top m a b / R ^ 2))) := by
    intro i hi
    obtain ⟨hl, ht, hx, he⟩ := h i hi
    have hu := term_le (a := a) (b := b) hl
    rw [he] at hu
    have hv := (Nat.le_div_iff_mul_le (Nat.pow_pos hR : 0 < R ^ 2)).mpr
      ((Nat.mul_le_mul_left (t i) (Nat.pow_le_pow_left hx.le 2)).trans hu)
    exact mem_range.mpr (by dsimp [f]; omega)
  have hinj : Set.InjOn f (↑E) := by
    intro i hi j hj he
    obtain ⟨_, ht, _, hi'⟩ := h i hi
    obtain ⟨_, ht', _, hj'⟩ := h j hj
    have he' : t i = t j := by dsimp [f] at he; omega
    rw [hf i hi, he', ← hf j hj, ← hj'] at hi'
    exact Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel hi')
  simpa only [card_range] using card_le_card_of_injOn f hmap hinj

private theorem small_count {a b m : ℕ} (hb : 0 < b) (hab : a.Coprime b)
    {E : Finset ℕ} {t x : ℕ → ℕ}
    (h : ∀ i ∈ E, i < m ∧ 0 < t i ∧ m < x i ∧ a + i * b = t i * x i ^ 2)
    (hl : ∀ i ∈ E, t i ≤ m.sqrt) :
    E.card ≤ m.sqrt * b.divisors.card := by
  let f := fun i => (t i - 1, key a b (t i) (x i))
  have hmap : Set.MapsTo f (↑E) (↑(range m.sqrt ×ˢ b.divisors)) := by
    intro i hi
    have := (h i hi).2.1
    have := hl i hi
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [f]; omega),
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hb.ne'⟩⟩
  have hinj : Set.InjOn f (↑E) := by
    intro i hi j hj he
    obtain ⟨hi', ht, hx, hi''⟩ := h i hi
    obtain ⟨hj', ht', hy, hj''⟩ := h j hj
    have he' : t i = t j := by
      have : t i - 1 = t j - 1 := congrArg Prod.fst he
      omega
    have hk : key a b (t i) (x i) = key a b (t j) (x j) := congrArg Prod.snd he
    rw [← he'] at hj'' hk
    exact key_unique hb hab ht hi'' hj'' hi' hj' hx hy hk
  simpa only [card_product, card_range] using card_le_card_of_injOn f hmap hinj

private theorem repeat_count {a b m : ℕ} (hb : 0 < b) (hab : a.Coprime b)
    {E : Finset ℕ} {t x : ℕ → ℕ}
    (h : ∀ i ∈ E, i < m ∧ 0 < t i ∧ m < x i ∧ a + i * b = t i * x i ^ 2)
    (hl : ∀ i ∈ E, m.sqrt < t i ∧ anchor a b (t i) < x i) :
    E.card ≤ ∑ q ∈ range m.sqrt, ((q + 1) * b).divisors.card := by
  let z := fun i => anchor a b (t i)
  let d := fun i => x i - z i
  let q := fun i => (x i + z i) * d i / b
  have hr (i : ℕ) (hi : i ∈ E) : t i < b ∧ 0 < q i ∧ q i ≤ m.sqrt ∧
      (x i + z i) * d i = q i * b := by
    obtain ⟨hi', _, hx, he⟩ := h i hi
    obtain ⟨ht, hz⟩ := hl i hi
    obtain ⟨hsmall, w, hw, hw', he'⟩ := repeat_data hb hab hi' hx he hz
    have hq : q i = w := by dsimp [q, d, z]; rw [he', Nat.mul_div_cancel _ hb]
    rw [hq]
    refine ⟨hsmall, hw, ?_, he'⟩
    by_contra! hh
    exact (lt_of_lt_of_le (Nat.lt_succ_sqrt m)
      (Nat.mul_le_mul ht hh)).not_ge hw'.le
  let f : ℕ → Σ _ : ℕ, ℕ := fun i => ⟨q i - 1, d i⟩
  let D := (range m.sqrt).sigma (fun r => ((r + 1) * b).divisors)
  have hmap : Set.MapsTo f (↑E) (↑D) := by
    intro i hi
    obtain ⟨_, hq, hq', he⟩ := hr i hi
    refine mem_sigma.mpr ⟨mem_range.mpr (by dsimp [f]; omega), ?_⟩
    change d i ∈ ((q i - 1 + 1) * b).divisors
    rw [Nat.sub_add_cancel hq]
    exact Nat.mem_divisors.mpr ⟨he ▸ dvd_mul_left _ _, (Nat.mul_pos hq hb).ne'⟩
  have hinj : Set.InjOn f (↑E) := by
    intro i hi j hj he
    obtain ⟨ht, hq, _, hu⟩ := hr i hi
    obtain ⟨hv, hq', _, hu'⟩ := hr j hj
    have hq'' : q i - 1 = q j - 1 := congrArg Sigma.fst he
    have hd : d i = d j := congrArg (fun u : Σ _ : ℕ, ℕ => u.2) he
    rw [show q j = q i by omega] at hu'
    exact repeat_unique hb hab ht hv (h i hi).2.2.2 (h j hj).2.2.2
      (hl i hi).2 (hl j hj).2 hd hu hu'
  simpa only [D, card_sigma] using card_le_card_of_injOn f hmap hinj

theorem large_root_bound {m R a b : ℕ} (hm : 0 < m) (hR : m ≤ R)
    (hb : 0 < b) (hab : a.Coprime b) :
    (largeRoots m R a b).card ≤ top m a b / R ^ 2 + m.sqrt * b.divisors.card +
      ∑ q ∈ range m.sqrt, ((q + 1) * b).divisors.card := by
  let E := largeRoots m R a b
  have aux (i : ℕ) : ∃ t x : ℕ, i ∈ E → 0 < t ∧ R < x ∧ a + i * b = t * x ^ 2 := by
    by_cases hi : i ∈ E
    · obtain ⟨t, x, h⟩ := (mem_filter.mp hi).2
      exact ⟨t, x, fun _ => h⟩
    · exact ⟨0, 0, fun h => (hi h).elim⟩
  choose t x hx using aux
  have h (i : ℕ) (hi : i ∈ E) : i < m ∧ 0 < t i ∧ m < x i ∧ a + i * b = t i * x i ^ 2 :=
    ⟨mem_range.mp (mem_filter.mp hi).1, (hx i hi).1, hR.trans_lt (hx i hi).2.1, (hx i hi).2.2⟩
  let P := fun i => x i = anchor a b (t i)
  let F := E.filter (fun i => ¬P i)
  let Q := fun i => t i ≤ m.sqrt
  have he := filter_card_add_filter_neg_card_eq_card (s := E) P
  have hf := filter_card_add_filter_neg_card_eq_card (s := F) Q
  have hu : (E.filter P).card ≤ top m a b / R ^ 2 := by
    refine first_count (t := t) (x := x) hb (hm.trans_le hR) ?_ (fun _ hi => (mem_filter.mp hi).2)
    intro i hi
    have hi' := (mem_filter.mp hi).1
    exact ⟨(h i hi').1, hx i hi'⟩
  have hv : (F.filter Q).card ≤ m.sqrt * b.divisors.card :=
    small_count (t := t) (x := x) hb hab
      (fun i hi => h i (mem_filter.mp (mem_filter.mp hi).1).1)
      (fun _ hi => (mem_filter.mp hi).2)
  have hw : (F.filter (fun i => ¬Q i)).card ≤
      ∑ q ∈ range m.sqrt, ((q + 1) * b).divisors.card := by
    apply repeat_count (t := t) (x := x) hb hab
      (fun i hi => h i (mem_filter.mp (mem_filter.mp hi).1).1)
    intro i hi
    obtain ⟨hi', hn⟩ := mem_filter.mp hi
    obtain ⟨hi'', hn'⟩ := mem_filter.mp hi'
    exact ⟨lt_of_not_ge hn, lt_of_le_of_ne (anchor_spec (hx i hi'').2.2).1 (Ne.symm hn')⟩
  change E.card ≤ _
  change _ + F.card = _ at he
  omega

end Steps
