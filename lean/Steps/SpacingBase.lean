import Steps.Shapes

/-! Fixed-length spacing, in an integer formulation.
All constants may depend on the length, order and loss parameter. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def powerIndex (m k : ℕ) := (k-1)*(m-2) + (k-2)
def num (m k : ℕ) := k * powerIndex m k
def den (m k : ℕ) := num m k + (k-1)

def Fast (m k : ℕ) : Prop :=
  ∀ B : ℕ, 0 < B → ∃ N d : ℕ, B ≤ N ∧ 0 < d ∧ Progression k m N d ∧
    B * d ^ den m k ≤ N ^ num m k

def Lower (m k : ℕ) : Prop :=
  ∀ p q : ℕ, p * den m k < q * num m k → ∀ R : ℕ, 0 < R →
    ∃ L : ℕ, ∀ N d : ℕ, L ≤ N → 0 < d → Progression k m N d → R * N ^ p < d ^ q

def form (m a b : ℕ) := ∏ i ∈ range m, (a+i*b)

/-- Binary form with one additional mark at infinity, at loss 1/t. -/
def Marks (m t C : ℕ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    top m a b ^ ((m-1)*t) ≤ C * top m a b * (b * rad (form m a b))^t

def AllLosses (m : ℕ) : Prop := ∀ t : ℕ, 1 ≤ t → ∃ C : ℕ, 0 < C ∧ Marks m t C

lemma index_sum {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) :
    powerIndex m k + m = k*(m-1) := by
  unfold powerIndex
  have h₁ : m-2+2 = m := by omega
  have h₂ : k-1+1 = k := by omega
  have h₃ : k-2+2 = k := by omega
  have h₄ : m-1+1 = m := by omega
  nlinarith only [congrArg (fun x => k*x) h₁,congrArg (fun x => k*x) h₄,
    congrArg (fun x => x*(m-2)) h₂,h₁,h₃]

lemma index_large {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) :
    k ≤ powerIndex m k := by
  unfold powerIndex
  have := Nat.le_mul_of_pos_right (k-1) (by omega : 0 < m-2)
  omega

lemma den_lower {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) : k^2 ≤ den m k :=
  (show k^2 ≤ k*powerIndex m k by rw [sq];exact Nat.mul_le_mul_left _ (index_large hm hk)).trans
    (Nat.le_add_right _ _)

lemma single_charge {k m a b : ℕ} (hk : 1 ≤ k) (ha : 0 < a) :
    rad (form m a b) ^ k ≤ top m a b ^ m * weight k m a b ^ (k-1) := by
  have hp : 0 < form m a b := prod_pos fun _ _ => by omega
  have hd : rad (form m a b) ^ k ∣ form m a b * weight k m a b ^ (k-1) := by
    apply power_product (fun _ h => Nat.prime_of_mem_primeFactors h)
    intro p h
    have hr := Nat.prime_of_mem_primeFactors h
    have hu := Nat.dvd_of_mem_primeFactors h
    by_cases ht : p ^ k ∣ form m a b
    · exact dvd_mul_of_dvd_left ht _
    obtain ⟨i,hi,hq⟩ := (hr.prime.dvd_finset_prod_iff (fun i => a+i*b)).mp hu
    have hn : ¬p ^ k ∣ a+i*b := fun hv => ht (hv.trans (dvd_prod_of_mem _ hi))
    have hw := forced ha (mem_range.mp hi) hr hq hn
    rw [show p^k = p * p^(k-1) by rw [← pow_succ',show (k-1).succ = k by omega]]
    exact Nat.mul_dvd_mul hu (pow_dvd_pow_of_dvd hw _)
  have he : form m a b ≤ top m a b ^ m := by
    rw [show top m a b ^ m = ∏ _ ∈ range m, top m a b by rw [prod_const,card_range]]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hi => term_le (mem_range.mp hi))
  exact (Nat.le_of_dvd (Nat.mul_pos hp (Nat.pow_pos (weight_pos _ _ _ _))) hd).trans
    (Nat.mul_le_mul_right _ he)

end Steps.Spacing
