import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Int.Basic
import Steps.BoxCharge

/-! A bounded list of primes suffices, uniformly over all nonzero quantities in the height budget. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {N Q n L M m : ℕ}

lemma prime_list (hQ : 0 < Q) (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ ∀ p ∈ A, p.Prime ∧ Q < p ∧ p ≤ 2^n * Q := by
  induction n with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih
    have hu : Q ≤ 2^n * Q := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨p,hp,hl,ht⟩ := Nat.exists_prime_lt_and_le_two_mul (2^n * Q) (hQ.trans_le hu).ne'
    have hn : p ∉ A := fun h => hl.not_ge (ha p h).2.2
    refine ⟨insert p A,by rw [card_insert_of_notMem hn,hA],fun z hz => ?_⟩
    rw [pow_succ',mul_assoc]
    rcases mem_insert.mp hz with rfl|h
    · exact ⟨hp,hu.trans_lt hl,ht⟩
    exact ⟨(ha z h).1,(ha z h).2.1,(ha z h).2.2.trans (by omega)⟩

set_option exponentiation.threshold 24000

def SupplyAt (E Q N M : ℕ) :=
  ∃ A : Finset ℕ, A.card ≤ N ∧ (∀ p ∈ A, p.Prime ∧ Q < p ∧ p ≤ N*Q) ∧
    ∀ z : ℤ, z ≠ 0 → |z| ≤ (M:ℤ)^E → ∃ p ∈ A, ¬(p:ℤ) ∣ z

lemma avoid {E : ℕ} (hQ : 1 < Q) (hM : M^E ≤ Q^n) (hN : 2^(n+1) ≤ N) :
    SupplyAt E Q N M := by
  obtain ⟨A,hA,ha⟩ := prime_list (by omega : 0 < Q) (n+1)
  have hn : n+1 ≤ N := (by have := Nat.lt_two_pow_self (n:=n+1);omega)
  refine ⟨A,hA.trans_le hn,fun p hp =>
    ⟨(ha p hp).1,(ha p hp).2.1,(ha p hp).2.2.trans (Nat.mul_le_mul_right _ hN)⟩,?_⟩
  intro z hz ht
  by_contra! he
  have hd : ∏ p ∈ A, p ∣ z.natAbs := by
    apply prod_primes_dvd _ (fun p hp => (ha p hp).1.prime)
    intro p hp
    simpa using Int.natAbs_dvd_natAbs.mpr (he p hp)
  have hu : z.natAbs ≤ M^E := by
    rw [← Int.natCast_natAbs] at ht
    exact_mod_cast ht
  have hl : Q^(n+1) ≤ ∏ p ∈ A, p := by
    rw [← hA,← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (ha p hp).2.1.le
  exact (Nat.pow_lt_pow_right hQ (Nat.lt_succ_self n)).not_ge
    (hl.trans ((Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd).trans (hu.trans hM)))

abbrev Supply (Q N M : ℕ) := SupplyAt 23000 Q N M

def stock (L : ℕ) := (L+1)*4*23000

theorem supply_large {E : ℕ} (hn : 1 < N) (hQ : N ≤ Q) (hu : m ≤ N^(L+1))
    (h : 2^((L+1)*4*E+1) ≤ N) : SupplyAt E Q N (m^4) := by
  apply avoid (n:=(L+1)*4*E) (hn.trans_le hQ) _ h
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hu 4) E).trans ?_
  rw [← pow_mul N (L+1) 4,← pow_mul]
  exact Nat.pow_le_pow_left hQ _

theorem supply (hn : 1 < N) (hQ : N ≤ Q) (hu : m ≤ N^(L+1)) (h : 2^(stock L+1) ≤ N) :
    Supply Q N (m^4) := by
  apply avoid (n:=stock L) (hn.trans_le hQ) _ h
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hu 4) 23000).trans ?_
  rw [← pow_mul N (L+1) 4,← pow_mul]
  exact Nat.pow_le_pow_left hQ (stock L)


end

end Steps.Curve
