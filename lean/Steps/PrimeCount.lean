import Steps.Density

/-! The least possible support and the cost of a few extra primes. -/

namespace Steps

open Nat Finset

def through (m : ℕ) := (range (m+1)).filter Nat.Prime

theorem card_budget {m a b e : ℕ} (hm : 2 ≤ m)
    (hw : support m a b ≤ primorial m * 2^e) :
    (allPrimes m a b).card ≤ (through m).card + e := by
  let F := allPrimes m a b
  let P := through m
  let T := F ∩ P
  have hf : T ⊆ F := inter_subset_left
  have hp : T ⊆ P := inter_subset_right
  change (∏ p ∈ F,p) ≤ (∏ p ∈ P,p) * 2^e at hw
  rw [← prod_sdiff hf, ← prod_sdiff hp, mul_right_comm _ _ (2^e)] at hw
  have ht : 0 < ∏ p ∈ T,p := prod_pos fun p h => (prime_of_all (hf h)).pos
  have hu := Nat.le_of_mul_le_mul_right hw ht
  have hu' : (∏ p ∈ P \ T,p) ≤ m ^ (P\T).card := by
    refine le_trans (prod_le_prod (g := fun _ => m) (fun _ _ => Nat.zero_le _) ?_) ?_
    · intro p h
      exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1)
    rw [prod_const]
  have hl : m ^ (F\T).card ≤ ∏ p ∈ F \ T,p := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p h
    obtain ⟨hf',ht'⟩ := mem_sdiff.mp h
    by_contra! he
    exact ht' (mem_inter.mpr ⟨hf',mem_filter.mpr ⟨mem_range.mpr (by omega),prime_of_all hf'⟩⟩)
  have hpow := (hl.trans hu).trans (Nat.mul_le_mul hu' (Nat.pow_le_pow_left hm e))
  rw [← pow_add] at hpow
  have hh := (Nat.pow_le_pow_iff_right (by omega : 1 < m)).mp hpow
  have h₁ := card_sdiff_add_card_eq_card hf
  have h₂ := card_sdiff_add_card_eq_card hp
  change F.card ≤ P.card + e
  omega

private def slot (p : ℕ) : ℕ := if p = 2 then 0 else p/2

private lemma slot_inj {m : ℕ} : Set.InjOn slot (↑(through m) : Set ℕ) := by
  intro p hp q hq he
  have hu := (mem_filter.mp hp).2
  have hv := (mem_filter.mp hq).2
  have h₁ := hu.eq_two_or_odd
  have h₂ := hv.eq_two_or_odd
  have := hu.two_le
  have := hv.two_le
  unfold slot at he
  split at he <;> split at he <;> omega

private lemma slot_set {m p : ℕ} (hm : 2 ≤ m) (h : p ∈ through m) :
    slot p ∈ range ((m+1)/2) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  have := mem_range.mp h₁
  have := h₂.eq_two_or_odd
  rw [mem_range]
  unfold slot
  split <;> omega

lemma card_through {m : ℕ} (hm : 2 ≤ m) :
    (through m).card ≤ (m+1)/2 := by
  rw [← card_range ((m+1)/2)]
  exact card_le_card_of_injOn slot (fun _ h => slot_set hm h) slot_inj

lemma spare_slots {m : ℕ} (hm : 9 ≤ m) :
    (through m).card + m/64 + 1 ≤ (m+1)/2 := by
  let bad := (range (m/64+1)).image (fun i => 4+3*i)
  let base := range ((m+1)/2)
  have hs : bad ⊆ base := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    exact mem_range.mpr (by omega)
  have hh : (through m).card ≤ (base\bad).card := by
    apply card_le_card_of_injOn slot _ slot_inj
    intro p hp
    refine mem_sdiff.mpr ⟨slot_set (by omega) hp, ?_⟩
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    have hpr := (mem_filter.mp hp).2
    have hv := hpr.eq_two_or_odd
    unfold slot at he
    have hep : p = 3*(3+2*i) := by split at he <;> omega
    have hd : 3 ∣ p := ⟨_,hep⟩
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp hd
    omega
  have hb : bad.card = m/64+1 := by
    unfold bad
    rw [card_image_of_injective _ (by intro i j h; dsimp at h; omega),card_range]
  have hq := card_sdiff_add_card_eq_card hs
  have : base.card = (m+1)/2 := card_range _
  omega

theorem small_support_height {m a b : ℕ} (hm : 9 ≤ m) (ha : 0 < a)
    (hab : a.Coprime b) (hw : support m a b ≤ window m) : top m a b < m^2 := by
  have ht := card_budget (by omega : 2 ≤ m) hw
  have hc := spare_slots hm
  by_contra! he
  have hf := many_primes (by omega) ha hab he
  omega

lemma short_support_height {m a b : ℕ} (hm : 4 ≤ m) (hu : m ≤ 8) (ha : 0 < a)
    (hab : a.Coprime b) (hw : support m a b ≤ window m) : top m a b ≤ 256 := by
  let n := m-1
  let r := (allPrimes m a b).card
  let H := top m a b
  have ht := card_budget (by omega : 2 ≤ m) hw
  have hv := card_through (by omega : 2 ≤ m)
  have hr : r ≤ (m+1)/2 := by unfold r; omega
  have hh : 0 < H := by unfold H top; omega
  have hrn : r < n := by unfold n; omega
  have h₁ := distinct_budget (by omega : 2 ≤ m) ha hab
  change H^n ≤ n^n * H^r at h₁
  have h₂ : H^(n-r) ≤ n^n := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hh (n := r))
    rwa [← pow_add, Nat.sub_add_cancel hrn.le]
  have h₃ : ∀ i ∈ range 9, 4 ≤ i → (i-1)^(i-1) ≤ 256^(i-1 - (i+1)/2) := by decide +kernel
  have h₄ := h₃ m (mem_range.mpr (by omega)) hm
  exact (Nat.pow_le_pow_iff_left (by omega : n-r ≠ 0)).mp
    ((h₂.trans h₄).trans (Nat.pow_le_pow_right (by decide) (by unfold n; omega)))

end Steps
