import Steps.BoxGap
import Steps.BoxTier

/-! Uniform conditions under which every triple in a horizontal window is collinear. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

def Tight (m N P a b Z : ℕ) :=
  Z*N ≤ m*P ∧ 24*top m a b*Z^3*N^4 ≤ (m*P)^4 ∧ 32*(m*b)*Z*N^2 ≤ (m*P)^2

lemma triple {X Z i j k p q : ℕ}
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hw : Inside S x X Z) (ht : Tight m N P a b Z)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hy : x j=x i+p) (hz : x k=x j+q) :
    q*t i+p*t k = (p+q)*t j ∧ (0 < p → p*q ≤ 2*b*N^3) := by
  have hl := (g _ hi).2.1
  have hx : 0 < x i := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hl)
  have hu : Z < x i := Nat.lt_of_mul_lt_mul_right (ht.1.trans_lt hl)
  have hid := (hw _ hi).1
  have hkd := (hw _ hk).2
  have hp : p+q ≤ Z := by omega
  have hz' : x k ≤ 2*x i := by omega
  have hc : 24*top m a b*Z^3 < x i^4 := by
    have he := ht.2.1.trans_lt ((Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mpr hl)
    rw [mul_pow] at he
    exact Nat.lt_of_mul_lt_mul_right he
  have hs : 32*(m*b)*Z < x i^2 := by
    have he := ht.2.2.trans_lt ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hl)
    rw [mul_pow] at he
    exact Nat.lt_of_mul_lt_mul_right he
  obtain ⟨h₁,_,_,h₁'⟩ := h _ hi
  obtain ⟨h₂,_,_,h₂'⟩ := h _ hj
  obtain ⟨h₃,_,_,h₃'⟩ := h _ hk
  obtain ⟨he,hf⟩ := forced_line hx hy hz hz' h₁ h₂ h₃ h₁' h₂' h₃' hp
    (Nat.le_add_right a ((m-1)*b)) hc hs
  exact ⟨he,fun hpos => close_gaps hx hy hz hpos h₂ h₃ h₃' (g _ hk).1 hf⟩


end

end Steps.Box
