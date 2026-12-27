import Steps.BoxDet
import Mathlib.Tactic.LinearCombination

/-! Integer coefficient lists and their first divided differences. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

def valAt (n : ℕ) (f : ℕ → ℤ) (x : ℤ) := ∑ i ∈ range n, x^i * f i

lemma val_zero (f : ℕ → ℤ) (x : ℤ) : valAt 0 f x = 0 := by simp [valAt]

lemma val_one (f : ℕ → ℤ) (x : ℤ) : valAt 1 f x = f 0 := by simp [valAt]

lemma val_succ (n : ℕ) (f : ℕ → ℤ) (x : ℤ) :
    valAt (n+1) f x = valAt n f x + x^n * f n := sum_range_succ _ _

lemma val_shift (n : ℕ) (f : ℕ → ℤ) (x : ℤ) :
    valAt (n+1) f x = x * valAt n (fun i => f (i+1)) x + f 0 := by
  unfold valAt
  rw [sum_range_succ',mul_sum]
  simp only [pow_succ',mul_assoc,pow_zero,one_mul]

lemma quotient_shift (n : ℕ) (f : ℕ → ℤ) (z : ℤ) :
    ∃ g : ℕ → ℤ, g n = f (n+1) ∧ ∀ x : ℤ,
      (x-z)*valAt (n+1) g x = valAt (n+2) f x-valAt (n+2) f z := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => f 1,rfl,fun x => ?_⟩
    simp only [val_succ,val_zero]
    ring
  | succ n ih =>
    obtain ⟨g,_,h⟩ := ih (fun i => f (i+1))
    let v : ℕ → ℤ := fun i => if i < n+1 then f (i+1) + z*g i else f (i+1)
    refine ⟨v,by simp [v],fun x => ?_⟩
    have hv : valAt (n+2) v x = valAt (n+2) (fun i => f (i+1)) x+z*valAt (n+1) g x := by
      rw [val_succ (n+1) v,val_succ (n+1) (fun i => f (i+1)),show v (n+1) = f (n+2) by simp [v]]
      rw [add_right_comm _ (x^(n+1) * f (n+2))]
      refine congrArg (· + x^(n+1)*f (n+2)) ?_
      unfold valAt
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [show v i = f (i+1)+z*g i from if_pos (mem_range.mp hi)]
      ring
    rw [hv,val_shift _ f,val_shift _ f]
    linear_combination z * h x

lemma val_dvd (n : ℕ) (f : ℕ → ℤ) (x z : ℤ) :
    x-z ∣ valAt n f x-valAt n f z := by
  cases n with
  | zero => simp [val_zero]
  | succ n =>
    cases n with
    | zero => simp [val_one]
    | succ n =>
      obtain ⟨g,_,hg⟩ := quotient_shift n f z
      exact ⟨_,(hg x).symm⟩


end

end Steps.Box
