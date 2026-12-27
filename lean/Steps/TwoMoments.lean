import Steps.ShortResidues

/-! Exact first moment and a bound for each pair in the second moment.
The b-coordinates need not form a sumset. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical

variable {q : ℕ} [NeZero q] {ι : Type} {r : ℕ}

def total (s : Finset ι) (a b : ι → ZMod q) (r : ℕ) (t x : ZMod q) :=
  ∑ i ∈ s, hit r (x+(b i+t*a i))

lemma first (s : Finset ι) (a b : ι → ZMod q) (hr : r ≤ q) (t : ZMod q) :
    ∑ x : ZMod q, total s a b r t x = s.card*r := by
  unfold total
  rw [sum_comm]
  have hh (i : ι) : ∑ x : ZMod q, hit r (x+(b i+t*a i)) = r :=
    (Equiv.sum_comp (Equiv.addRight (b i+t*a i)) (hit r)).trans (sum_hit hr)
  simp only [hh,sum_const,smul_eq_mul]

lemma pair_translation (u v A B t : ZMod q) (r : ℕ) :
    ∑ x : ZMod q, hit r (x+(A+t*u))*hit r (x+(B+t*v)) =
    ∑ x : ZMod q, hit r x * hit r (x+(B-A)+t*(v-u)) := by
  rw [← Equiv.sum_comp (Equiv.addRight (A+t*u)) (fun x => hit r x * hit r (x+(B-A)+t*(v-u)))]
  refine sum_congr rfl fun x _ => ?_
  change _ = hit r (x+(A+t*u))*hit r (x+(A+t*u)+(B-A)+t*(v-u))
  rw [show x+(A+t*u)+(B-A)+t*(v-u) = x+(B+t*v) by ring]

lemma pair_bound (u v A B : ZMod q) (hr : r ≤ q) :
    (∑ t : ZMod q, ∑ x : ZMod q, hit r (x+(A+t*u))*hit r (x+(B+t*v))) ≤
    r*(r+q.gcd (v-u).val) := by
  simp_rw [pair_translation]
  rw [sum_comm]
  refine le_trans (b := ∑ x : ZMod q, hit r x*(r+q.gcd (v-u).val)) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (linear_visits _ _ _)
  rw [← sum_mul,sum_hit hr]

noncomputable def overlap (s : Finset ι) (a : ι → ZMod q) :=
  ∑ i ∈ s, ∑ j ∈ s, q.gcd (a j-a i).val

lemma second (s : Finset ι) (a b : ι → ZMod q) (hr : r ≤ q) :
    (∑ t : ZMod q, ∑ x : ZMod q, (total s a b r t x)^2) ≤
      (s.card*r)^2 + r*overlap s a := by
  have hh (t x : ZMod q) : (total s a b r t x)^2 =
      ∑ i ∈ s, ∑ j ∈ s, hit r (x+(b i+t*a i))*hit r (x+(b j+t*a j)) := by
    rw [sq,total,sum_mul]
    simp_rw [mul_sum]
  simp_rw [hh]
  rw [show (∑ t : ZMod q, ∑ x : ZMod q, ∑ i ∈ s, ∑ j ∈ s,
      hit r (x+(b i+t*a i))*hit r (x+(b j+t*a j))) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ t : ZMod q, ∑ x : ZMod q,
      hit r (x+(b i+t*a i))*hit r (x+(b j+t*a j)) by
        conv_lhs =>
          arg 2
          ext t
          rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        conv_lhs =>
          arg 2
          ext t
          rw [sum_comm]
        rw [sum_comm]]
  refine (sum_le_sum (s := s) fun i _ => sum_le_sum (s := s) fun j _ =>
    pair_bound (a i) (a j) (b i) (b j) hr).trans_eq ?_
  simp only [mul_add,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,overlap]
  ring

end Steps.Grid
