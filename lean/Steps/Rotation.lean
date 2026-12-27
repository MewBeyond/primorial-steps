import Steps.Flow

/-! Differential identities reducing the index by one. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical
open Polynomial

noncomputable section

lemma flow_pair (b : ℤ) (n : ℕ) :
    delta b (3*(n+1:ℤ[X])+1) (Z b (n+1)) =
      -(gain (n+1):ℤ[X])*C b*E b*Z b n ∧
    E b*delta b (3*(n:ℤ[X])+1) (Z b n) =
      -C b*(Z b (n+1)+(2*(n:ℤ[X])+1)*V b*Z b n) := by
  induction n with
  | zero =>
    have hh := flow_base b
    norm_num at hh ⊢
    exact hh
  | succ n ih =>
    obtain ⟨hd,he⟩ := ih
    have h₁ : derivative (-(2*((n:ℤ[X])+1)+1))=0 := by
      simp only [derivative_neg,derivative_add,derivative_mul,derivative_natCast,
        derivative_one,derivative_ofNat]
      ring
    rw [Nat.cast_succ,flow_recur]
    constructor
    · have ha : 3*((n:ℤ[X])+1+1)+1=3+(3*((n:ℤ[X])+1)+1) := by ring
      have hb : 3*((n:ℤ[X])+1)+1=3+(3*(n:ℤ[X])+1) := by ring
      rw [delta_add,delta_const h₁,delta_const derivative_natCast,ha,
        delta_mul,hd,delta_V,delta_mul,delta_E,hb,delta_mul,delta_E,he,
        gain_cast (by omega : 0 < n+1),gain_cast (by omega : 0 < n+2)]
      push_cast
      ring
    rw [hd]
    ring

lemma flow_main (b : ℤ) (n : ℕ) :
    2*radius b*derivative (Z b (n+1)) =
      (3*(n+1:ℤ[X])+1)*(2*X+C b)*Z b (n+1) -
      (gain (n+1):ℤ[X])*C b*E b*Z b n := by
  have h := (flow_pair b n).1
  unfold delta at h
  linear_combination h

end

end Steps.Spacing.Mark
