import Steps.NeighborCost

/-! Extending either row by one term costs a single additional factor of the parameter. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing

def Row (m k : ℕ) (f : ℕ → ℕ → ℕ) (L : ℕ) : Prop :=
  ∃ C : ℕ, ∀ x D : ℕ, 2 ≤ x → D^k ∣ pair x → ∃ a b : ℕ,
    0 < a ∧ 0 < b ∧ a ≤ x ∧ b ≤ x ∧ x ≤ top m a b ∧
    (∀ y : ℕ, f (y*a) (y*b) ≤ 2*y) ∧ Funded m k x D a b L C

lemma extend_row {m k L : ℕ} {f : ℕ → ℕ → ℕ} (h : Row m k f L) :
    Row (m+1) k f (L+1) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C*(m+1),fun x D hx hd => ?_⟩
  obtain ⟨a,b,ha,hb,ha',hb',ht,hf,T,hT,h₁,h₂⟩ := hC x D hx hd
  have hz : 0 < a+m*b := by omega
  have hu : a+m*b ≤ (m+1)*x := by
    rw [add_mul,one_mul,add_comm (m*x)]
    exact Nat.add_le_add ha' (Nat.mul_le_mul_left _ hb')
  refine ⟨a,b,ha,hb,ha',hb',ht.trans ?_,hf,T*(a+m*b),by positivity,fun i hi => ?_,?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : m-1 ≤ m+1-1)) _
  · rw [mul_pow]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
    · rw [mul_assoc,← pow_succ]
      exact full_mul (full_power hT) (full_pow_more hz (by omega))
    rw [mul_right_comm]
    exact full_mul (h₁ i he) (full_power hz)
  rw [mul_right_comm T]
  exact (Nat.mul_le_mul h₂ hu).trans_eq (by rw [pow_succ];ring)

theorem normal_rows {m k : ℕ} (hm : 2 ≤ m) (hk : 0 < k) : Row m k difference m := by
  induction m,hm using Nat.le_induction with
  | base =>
    exact ⟨2,fun x D hx hd => ⟨x,1,by omega,by decide,le_rfl,by omega,n_le ..,
      fun y => by unfold difference;omega,normal_row hx hk hd⟩⟩
  | succ _ _ ih => exact extend_row ih

theorem reverse_rows {m k : ℕ} (hm : 3 ≤ m) (hk : 0 < k) : Row m k start (m-1) := by
  induction m,hm using Nat.le_induction with
  | base =>
    exact ⟨4,fun x D hx hd => ⟨2,x-1,by decide,by omega,hx,by omega,by unfold top;omega,
      fun y => by unfold start;omega,reverse_row hx hk hd⟩⟩
  | succ m hm ih => rw [show m+1-1=m-1+1 by omega];exact extend_row ih

end Steps.Tree
