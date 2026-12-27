import Steps.BinaryCost

/-! A numerical scale for simultaneous coverage. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical

lemma scales {q H : ℕ} (hh : 1 < H) (hq : H ≤ q) :
    ∃ r : ℕ, 0 < r ∧ r ≤ q ∧ q < H*r ∧ H*r ≤ 2*q := by
  have hh' : 0 < H := by omega
  refine ⟨q/H+1,Nat.succ_pos _,?_,?_,?_⟩
  · exact Nat.div_lt_self (by omega) hh
  · rw [Nat.mul_succ]
    have h := Nat.mod_add_div q H
    have h' := Nat.mod_lt q hh'
    omega
  rw [Nat.mul_succ]
  have h := Nat.mod_add_div q H
  omega

lemma six {n : ℕ} (hn : 0 < n) : (2^n)^2*3^(6*n) < 4^(6*n) := by
  rw [← pow_mul,mul_comm n 2,pow_mul,pow_mul,← mul_pow,pow_mul]
  exact Nat.pow_lt_pow_left (by decide) hn.ne'

variable {q : ℕ} [NeZero q]

theorem uniform {s : Finset ℕ} {a : Finset ℕ → ZMod q}
    (b : Finset ℕ → ZMod q) {H : ℕ} (hh : 1 < H) (hq : H ≤ q)
    (ht : H^2*3^s.card < 4^s.card)
    (hp : ∀ p ∈ s, p.Prime ∧ p ∣ q) (hs : Separate s a) :
    ∃ t : ZMod q, ∀ x : ZMod q, ∃ i ∈ s.powerset,
      H*(x+(b i+t*a i)).val < 4*q := by
  obtain ⟨r,hr,hl,hu,hv⟩ := scales hh hq
  have hc := sufficient (NeZero.pos q) hu ht
  rw [← card_powerset] at hc
  obtain ⟨t,h⟩ := cover b hr hl ((Nat.mul_le_mul_left q (binary_cost hp hs)).trans_lt hc)
  refine ⟨t,fun x => ?_⟩
  obtain ⟨i,hi,hj⟩ := h x
  exact ⟨i,hi,(Nat.mul_lt_mul_of_pos_left hj (show 0 < H by omega)).trans_le
    (by nlinarith only [hv])⟩

end Steps.Grid
