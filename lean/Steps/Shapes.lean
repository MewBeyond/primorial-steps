import Steps.Main

/-! Exact costs for a prescribed primitive progression, at arbitrary height. -/

namespace Steps

open Nat Finset
open scoped Classical

noncomputable def defects (k m a b : ℕ) : Finset ℕ :=
  (range (top m a b + 1)).filter (fun p =>
    p.Prime ∧ ∃ i < m, p ∣ a + i * b ∧ ¬p ^ k ∣ a + i * b)

noncomputable def weight (k m a b : ℕ) : ℕ := ∏ p ∈ defects k m a b, p

lemma weight_pos (k m a b : ℕ) : 0 < weight k m a b :=
  prod_pos fun _ hp => (mem_filter.mp hp).2.1.pos

lemma forced {p k m a b i : ℕ} (ha : 0 < a) (hi : i < m)
    (hp : p.Prime) (hd : p ∣ a + i * b) (ht : ¬p ^ k ∣ a + i * b) :
    p ∣ weight k m a b := by
  have hle := (Nat.le_of_dvd (by omega) hd).trans (term_le hi)
  exact dvd_prod_of_mem (fun p => p) (show p ∈ defects k m a b from
    mem_filter.mpr ⟨mem_range.mpr (by omega), hp, i, hi, hd, ht⟩)

lemma weight_cover {k a : ℕ} (hk : 2 ≤ k) (ha : 0 < a) (m b : ℕ) :
    Covers m a b (weight k m a b) := by
  intro i hi p hp hd
  by_cases h : p ^ 2 ∣ a + i * b
  · exact Or.inl h
  · exact Or.inr (forced ha hi hp hd (fun ht => h (Nat.pow_dvd_of_le_of_pow_dvd hk ht)))

theorem shape_iff {k m a b g : ℕ} (hm : 2 ≤ m) (ha : 0 < a)
    (hab : a.Coprime b) (hg : 0 < g) :
    Progression k m (g * a) (g * b) ↔ Full k g ∧ weight k m a b ^ k ∣ g := by
  constructor
  · intro h
    have ht : ∀ i < m, Full k (g * (a + i * b)) := by
      intro i hi
      rw [mul_add, mul_left_comm g i]
      exact h i hi
    have hfg := full_factor hm hg hab ht
    refine ⟨hfg, power_product (fun _ hp => (mem_filter.mp hp).2.1) ?_⟩
    intro p hp
    obtain ⟨hp', i, hi, hd, hn⟩ := (mem_filter.mp hp).2
    apply hfg.2 p hp'
    by_contra hn'
    exact hn (((hp'.coprime_iff_not_dvd.mpr hn').pow_left k).dvd_of_dvd_mul_left
      ((ht i hi).2 p hp' (dvd_mul_of_dvd_right hd _)))
  · rintro ⟨hfg, hw⟩ i hi
    rw [mul_left_comm i g, ← mul_add]
    refine ⟨Nat.mul_pos hg (by omega), ?_⟩
    intro p hp hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact dvd_mul_of_dvd_left (hfg.2 p hp hd) _
    by_cases ht : p ^ k ∣ a + i * b
    · exact dvd_mul_of_dvd_right ht _
    · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow_of_dvd (forced ha hi hp hd ht) k) hw) _

theorem shape_least {k m a b : ℕ} (hm : 2 ≤ m) (ha : 0 < a) (hab : a.Coprime b) :
    IsLeast {g : ℕ | 0 < g ∧ Progression k m (g * a) (g * b)} (weight k m a b ^ k) := by
  have h := full_power (k := k) (weight_pos k m a b)
  refine ⟨⟨h.1, (shape_iff hm ha hab h.1).mpr ⟨h, dvd_refl _⟩⟩, ?_⟩
  rintro g ⟨hg, hf⟩
  exact Nat.le_of_dvd hg ((shape_iff hm ha hab hg).mp hf).2

theorem minimum_criterion {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    IsLeast {d : ℕ | Fits k m d} (primorial m ^ k) ↔
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → primorial m ^ k ≤ weight k m a b ^ k * b := by
  constructor
  · intro h a b ha hb hab
    have ht := (shape_least (k := k) (by omega : 2 ≤ m) ha hab).1
    exact h.2 (show Fits _ _ _ from ⟨Nat.mul_pos ht.1 hb, _, Nat.mul_pos ht.1 ha, ht.2⟩)
  · intro h
    refine ⟨(canonical hk hm (full_power (primorial_pos m)) (dvd_refl _)).fits, ?_⟩
    rintro d ⟨hd, N, hn, hf⟩
    let g := N.gcd d
    let a := N / g
    let b := d / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
    have he : g * a = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
    have he' : g * b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
    have ha : 0 < a := Nat.pos_of_mul_pos_left (he.symm ▸ hn : 0 < g * a)
    have hb : 0 < b := Nat.pos_of_mul_pos_left (he'.symm ▸ hd : 0 < g * b)
    have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
    have hh : Progression k m (g * a) (g * b) := by rwa [he, he']
    have hu := (shape_least (by omega : 2 ≤ m) ha hab (k := k)).2
      (show 0 < g ∧ Progression k m (g * a) (g * b) from ⟨hg, hh⟩)
    exact (h a b ha hb hab).trans ((Nat.mul_le_mul_right b hu).trans_eq he')

end Steps
