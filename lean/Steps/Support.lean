import Steps.SupportShort

/-! The full radical in the first window, with no height hypothesis. -/

namespace Steps

open Nat Finset

lemma support_cover {m a b : ℕ} (ha : 0 < a) : Covers m a b (support m a b) :=
  fun _ hi _ hp hd => .inr (dvd_prod_of_mem (fun p => p) (term_prime ha hi hp hd))

theorem support_rigidity {m a b : ℕ} (hm : 4 ≤ m) (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (hw : support m a b ≤ window m) :
    b = 1 ∧ a ≤ m := by
  rcases le_or_gt m 8 with h | h
  · exact Cert.short_support hm h ha hb hab hw
  exact low_rigidity hm ha hb hab (support_pos m a b) hw (support_cover ha)
    (small_support_height h ha hab hw).le

lemma support_interval {m a : ℕ} (hm : 4 ≤ m) (ha : 0 < a) (hu : a ≤ m) :
    support m a 1 = primorial (a+m-1) := by
  apply Nat.dvd_antisymm
  · apply prod_primes_dvd _ (fun _ h => (Nat.prime_of_mem_primeFactors h).prime)
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    obtain ⟨i,hi,hd⟩ := (h.prime.dvd_finset_prod_iff _).mp (Nat.dvd_of_mem_primeFactors hp)
    have ht := Nat.le_of_dvd (show 0 < a+i*1 by omega) hd
    have := mem_range.mp hi
    exact prime_dvd_primorial h (by omega)
  · apply prod_primes_dvd _ (fun _ h => (mem_filter.mp h).2.prime)
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    obtain ⟨i,hi,hp',_⟩ := simple_slot hm hu hp (Nat.le_of_lt_succ (mem_range.mp h))
    exact dvd_prod_of_mem (fun p => p) (term_prime ha hi hp (by simpa using hp'))

theorem support_iff {m a b : ℕ} (hm : 4 ≤ m) (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) :
    support m a b ≤ window m ↔ b = 1 ∧ a ≤ m ∧ primorial (a+m-1) ≤ window m := by
  constructor
  · intro hw
    obtain ⟨rfl,hu⟩ := support_rigidity hm ha hb hab hw
    exact ⟨rfl,hu,(support_interval hm ha hu).symm.trans_le hw⟩
  · rintro ⟨rfl,hu,hw⟩
    rwa [support_interval hm ha hu]

theorem support_lower {m a b : ℕ} (hm : 4 ≤ m) (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) : primorial m ≤ support m a b := by
  rcases le_or_gt (support m a b) (window m) with hw | hw
  · obtain ⟨rfl,hu⟩ := support_rigidity hm ha hb hab hw
    rw [support_interval hm ha hu]
    exact Nat.le_of_dvd (primorial_pos _) (primorial_dvd (by omega))
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(m/64))).trans hw.le

/-- The finite all-orders test now has no extra comparison at saturation. -/
def BoundedOrders (K : ℕ) : Prop :=
  ∀ m a b : ℕ, InBox K m a b → ∀ k ≥ 2, 2^k ≤ top m a b →
    primorial m ^ k ≤ weight k m a b ^ k * b

theorem bounded_orders_iff {K : ℕ} (hk' : 0 < K) (hf : IntegerABC K) :
    (∀ m ≥ 4, ∀ k ≥ 2, IsLeast {d : ℕ | Fits k m d} (primorial m ^ k)) ↔ BoundedOrders K := by
  rw [finite_all hk' hf]
  refine ⟨fun h m a b hb => (h m a b hb).2, ?_⟩
  intro h m a b ht
  obtain ⟨hm,_,ha,hb,hab,_⟩ := ht.1
  exact ⟨support_lower hm ha hb hab,h m a b ht⟩

end Steps
