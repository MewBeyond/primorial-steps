import Steps.Shapes

/-! The first family with reduced step two, including the small-start restriction. -/

namespace Steps

open Nat Finset

private lemma step_two_slot {p a : ℕ} (hp : Nat.Prime p) (hne : p ≠ 2) :
    ∃ i < p, p ∣ a + i * 2 := by
  let u := (p - a % p) % p
  have hu : u < p := Nat.mod_lt _ hp.pos
  have hd : p ∣ a + u := by
    apply Nat.dvd_of_mod_eq_zero
    have hr := Nat.mod_lt a hp.pos
    rw [Nat.add_mod]
    dsimp [u]
    rw [Nat.mod_mod, Nat.add_mod_mod, Nat.add_sub_of_le hr.le, Nat.mod_self]
  have hpo := hp.eq_two_or_odd.resolve_left hne
  by_cases h : u % 2 = 0
  · exact ⟨u / 2, by omega, by rwa [show u / 2 * 2 = u by omega]⟩
  · refine ⟨(u + p) / 2, by omega, ?_⟩
    rw [show (u + p) / 2 * 2 = u + p by omega, ← add_assoc]
    exact dvd_add hd (dvd_refl _)

private lemma odd_hit {m a p S : ℕ} (hm : 6 ≤ m) (ham : a ≤ m) (ha : a.Coprime 2)
    (hs : Covers m a 2 S) (hp : p.Prime) (hne : p ≠ 2) (hl : p ≤ top m a 2) : p ∣ S := by
  rcases le_or_gt a p with h | h
  · have hp' := hp.eq_two_or_odd.resolve_left hne
    have ha' := Nat.odd_iff.mp (Nat.coprime_two_right.mp ha)
    unfold top at hl
    have ht := hs ((p-a)/2) (by omega) p hp
    rw [show a + (p - a) / 2 * 2 = p by omega] at ht
    exact (ht (dvd_refl _)).resolve_left (prime_simple p hp)
  obtain ⟨i, hi, hd⟩ := step_two_slot (a := a) hp hne
  have him : i < m := by omega
  rcases hs i him p hp hd with h2 | h2
  · have hle := Nat.le_of_dvd (by omega) h2
    have hmp : 2 * p ≤ m := by
      by_cases h4 : 4 ≤ p
      · nlinarith
      · omega
    exact hit_small ha hs him hp hd hmp
  · exact h2

theorem odd_weight {k m a : ℕ} (hk : 2 ≤ k) (hm : 6 ≤ m)
    (ha : 0 < a) (ham : a ≤ m) (hodd : a.Coprime 2) :
    weight k m a 2 = primorial (top m a 2) / 2 := by
  have hl : 2 ≤ top m a 2 := by unfold top; omega
  have h2 := prime_dvd_primorial Nat.prime_two hl
  apply Nat.dvd_antisymm
  · apply prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.1.prime)
    intro p hp
    obtain ⟨hl', hp', i, _, hd, _⟩ := mem_filter.mp hp
    have hcp := Nat.Coprime.coprime_dvd_left hd
      ((Nat.coprime_add_mul_right_left a 2 i).mpr hodd)
    apply hcp.dvd_of_dvd_mul_left
    rw [Nat.mul_div_cancel' h2]
    exact prime_dvd_primorial hp' (Nat.le_of_lt_succ (mem_range.mp hl'))
  · apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [Nat.mul_div_cancel' h2]
    apply prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.prime)
    intro p hp
    obtain ⟨hl', hp'⟩ := mem_filter.mp hp
    by_cases hne : p = 2
    · rw [hne]; exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right (odd_hit hm ham hodd (weight_cover hk ha m 2)
      hp' hne (Nat.le_of_lt_succ (mem_range.mp hl'))) _

theorem odd_minimum {k m : ℕ} (hk : 2 ≤ k) (hm : 6 ≤ m) :
    IsLeast {d : ℕ | ∃ a g : ℕ, 0 < a ∧ a ≤ m ∧ a.Coprime 2 ∧ 0 < g ∧
        d = g * 2 ∧ Progression k m (g * a) d} ((primorial (2 * m) / 2) ^ k * 2) := by
  have ho : Nat.Coprime 1 2 := Nat.coprime_one_left _
  have hv := odd_weight hk hm (by decide : 0 < 1) (by omega) ho
  have he : primorial (top m 1 2) = primorial (2 * m) := by
    have ht : top m 1 2 = 2 * m - 1 := by unfold top; omega
    have hu : Odd (2 * m - 1) := Nat.odd_iff.mpr (by omega)
    have h := primorial_succ (by omega) hu
    rw [show 2 * m - 1 + 1 = 2 * m by omega] at h
    exact (congrArg primorial ht).trans h.symm
  rw [he] at hv
  constructor
  · have h := (shape_least (k := k) (by omega : 2 ≤ m) (by decide : 0 < 1) ho).1
    change 0 < weight k m 1 2 ^ k ∧ Progression k m (_ * 1) (_ * 2) at h
    rw [hv] at h
    exact ⟨1, _, by decide, by omega, ho, h.1, rfl, h.2⟩
  · rintro d ⟨a, g, ha, ham, hao, hg, rfl, hp⟩
    have ht : primorial (2 * m) ∣ primorial (top m a 2) := by
      rw [← he]
      exact primorial_dvd (by unfold top; omega)
    have hw := Nat.le_of_dvd (primorial_pos _) ht
    have hu := (shape_least (k := k) (by omega : 2 ≤ m) ha hao).2
      (show 0 < g ∧ Progression k m (g * a) (g * 2) from ⟨hg, hp⟩)
    rw [odd_weight hk hm ha ham hao] at hu
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.div_le_div_right hw) k).trans hu)

end Steps
