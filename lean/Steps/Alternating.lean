import Steps.Translate

/-! A certificate with explicit degree and disjoint parity supports. -/

namespace Steps.Pack

open Nat Finset
open scoped Classical

def Alternating (n d : ℕ) (p q : List ℕ) : Prop :=
  p.length = d ∧ q.length = d ∧
  (∀ i ∈ p, i ≤ n ∧ i%2=0) ∧ (∀ i ∈ q, i ≤ n ∧ i%2=1) ∧ Joint n p q

theorem alternating {n : ℕ} (hn : 1 ≤ n) :
    ∃ p q : List ℕ, Alternating n (2^(n-1)) p q := by
  induction n,hn using Nat.le_induction with
  | base =>
    refine ⟨[0],[1],rfl,rfl,by simp,by simp,[],[1],?_⟩
    intro x y
    simp [form,value]
  | succ n hn ih =>
    obtain ⟨p,q,hp,hq,he,ho,hj⟩ := ih
    have hd : p.length+q.length = 2^(n+1-1) := by
      rw [hp,hq,show n+1-1 = n-1+1 by omega,pow_succ];omega
    have hh : n+1 ≤ p.length+q.length := by rw [hd];simp;exact Nat.lt_two_pow_self
    refine ⟨p++translate q,q++translate p,by simpa [translate] using hd,
      by simpa [translate,add_comm] using hd,?_,?_,hj.next (hp.trans hq.symm) hh⟩
    · intro i hi
      rcases List.mem_append.mp hi with h|h
      · have := he i h;omega
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      have := ho j hj
      omega
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · have := ho i h;omega
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have := he j hj
    omega

lemma form_dvd {p : List ℕ} {J : Finset ℕ} (hp : ∀ i ∈ p, i ∈ J) (x y : ℕ) :
    form p x y ∣ (∏ i ∈ J, (x+i*y))^p.length := by
  induction p with
  | nil => simp [form]
  | cons i is ih =>
    rw [List.length_cons,pow_succ']
    exact Nat.mul_dvd_mul (dvd_prod_of_mem _ (hp i List.mem_cons_self))
      (ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)))

lemma unit_lower {q : List ℕ} (hq : ∀ i ∈ q, i%2 = 1) (x y : ℕ) :
    (x+y)^q.length ≤ form q x y := by
  induction q with
  | nil => simp [form]
  | cons j q ih =>
    have hj := hq j List.mem_cons_self
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.add_le_add_left (Nat.le_mul_of_pos_left y (by omega : 0 < j)) x)
      (ih (fun i hi => hq i (List.mem_cons_of_mem _ hi)))

end Steps.Pack
