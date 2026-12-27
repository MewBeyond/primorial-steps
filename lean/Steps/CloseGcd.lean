import Steps.PaidHeight

/-! Integer upper exponents converging to the common lower bound. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma charge_index {k p e : ℕ} (hk : 3 ≤ k) (he : (k-1)*p+2=2*e) :
    ∃ j : ℕ, k*p+j=3*e ∧ (k-1)*(k*j)=common 3 k*e + 2*k^2 := by
  have hs := Nat.sub_add_cancel (by omega : 1 ≤ k)
  have hu : k*p+2=p+2*e := by nlinarith only [he,congrArg (fun z => z*p) hs]
  have hv : 2*p ≤ 2*e := by nlinarith only [he,Nat.mul_le_mul_right p (by omega : 2 ≤ k-1)]
  let j := 3*e-k*p
  have hj : k*p+j=3*e := by unfold j;omega
  refine ⟨j,hj,?_⟩
  have hg : common 3 k + k^2 = k*((k-1)+(k-2)) := by
    simpa [num,powerIndex] using common_eq (Or.inl ⟨le_rfl,hk⟩)
  have h₁ : (k-1)+(k-2)+3=2*k := by omega
  nlinarith only [congrArg (fun z => z*e) hg,congrArg (fun z => k*z*e) h₁,
    congrArg (fun z => (k-1)*k*z) hj,congrArg (fun z => k*k*z) he,
    congrArg (fun z => k*e*z) hs]

def GcdAt (m k e L : ℕ) : Prop :=
  ∃ a : ℕ, (k-1)*a=common m k*e+L ∧ Attains m k Nat.gcd a (a+e)

lemma GcdAt.next {m k e L : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) (h : GcdAt m k e L) :
    GcdAt (m+1) k e L := by
  obtain ⟨a,ha,hh⟩ := h
  refine ⟨a+k*e,?_,add_gcd_term (by omega) hh⟩
  rw [common_more (Or.inl ⟨hm,hk⟩),mul_add,ha]
  ring

theorem gcd_exponents {h k m : ℕ} (hh : h ≤ 1) (hm : 3 ≤ m)
    (hk : 3 ≤ k) (ho : 4-h ∣ k) (n : ℕ) :
    GcdAt m k ((k^2)^n) (2*k^2) := by
  induction m,hm using Nat.le_induction with
  | base =>
    obtain ⟨p,hp,ht⟩ := many_triples hh hk ho n
    obtain ⟨j,hj,hg⟩ := charge_index hk hp
    exact ⟨_,hg,ht.gcd hj⟩
  | succ m hm ih => exact ih.next hm hk

lemma GcdAt.approaches {m k e L p q : ℕ} (h : GcdAt m k e L)
    (hp : common m k*q < finish (common m k) k*p) (he : L*q < e) :
    ∀ R : ℕ, 0 < R → ∃ N d : ℕ, 0 < N ∧ 0 < d ∧ R ≤ top m N d ∧
      Progression k m N d ∧ R*(N.gcd d)^q < (top m N d)^p := by
  obtain ⟨a,ha,hh⟩ := h
  apply hh.approaches p q
  by_contra! hn
  unfold finish at hp
  nlinarith only [Nat.mul_le_mul_left e hp,he, Nat.mul_le_mul_left (k-1) hn,
    congrArg (fun z => z*q) ha,congrArg (fun z => z*p) ha,Nat.zero_le (L*p)]

theorem high_gcd {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (ho : 3 ∣ k ∨ 4 ∣ k) :
    Approaches m k Nat.gcd (common m k) (finish (common m k) k) := by
  intro p q hp
  let n := 2*k^2*q
  have hl : n < (k^2)^n := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by nlinarith) _)
  rcases ho with h|h
  · exact (gcd_exponents (by decide : 1 ≤ 1) hm hk h n).approaches hp hl
  exact (gcd_exponents (by decide : 0 ≤ 1) hm hk h n).approaches hp hl

end Steps.Spacing
