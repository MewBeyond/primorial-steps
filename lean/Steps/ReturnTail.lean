import Steps.ReturnBand
import Mathlib.Tactic.FieldSimp

/-! A finite dyadic estimate for the tail of reciprocal prime squares. -/

namespace Steps.Returns

open Finset Filter Steps.Sieve
open scoped Classical BigOperators

noncomputable section

variable {m n p q s t X Y U V H D i j r : ℕ} {c δ : ℝ}

open Real

variable {A : Finset ℕ}

lemma log_count (hy : 512 ≤ Y)
    (h : ∀ p ∈ A, p.Prime ∧ Y < p ∧ p ≤ 2*Y) :
    (A.card:ℝ) * log Y ≤ 6*Y := by
  have hp : 0 < ∏ p ∈ A, p := prod_pos (fun p hp => (h p hp).1.pos)
  have hd : ∏ p ∈ A, p ∣ primorial (2*Y) := by
    apply prod_primes_dvd _ (fun p hp => (h p hp).1.prime)
    intro p hp
    exact dvd_prod_of_mem (fun j => j) (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (h p hp).2.2),(h p hp).1⟩)
  have hu : ∏ p ∈ A, (p:ℝ) ≤ (4:ℝ)^(2*Y) :=
    by rw [← Nat.cast_prod];exact_mod_cast (Nat.le_of_dvd (primorial_pos _) hd).trans (primorial_le_4_pow _)
  have hv := log_le_log (by rw [← Nat.cast_prod];exact_mod_cast hp) hu
  rw [log_prod _ _ (fun p hp => by have := (h p hp).1.pos;positivity),log_pow] at hv
  have ht : (A.card:ℝ)*log Y ≤ ∑ p ∈ A, log (p:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => log_le_log (by positivity) (by exact_mod_cast (h p hp).2.1.le)
  push_cast at hv
  refine ht.trans (hv.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)) (Nat.cast_nonneg (α:=ℝ) Y)]

lemma short_tail (hy : 512 ≤ Y)
    (h : ∀ p ∈ A, p.Prime ∧ Y < p ∧ p ≤ 2*Y) :
    (∑ p ∈ A, 1/(p:ℝ)^2) ≤ 6/((Y:ℝ)*log Y) := by
  have hl : 0 < log Y := by linarith [log_scale hy]
  have hx : (0:ℝ) < Y := by positivity
  refine (sum_le_sum (s:=A) (g:=fun _ => 1/(Y:ℝ)^2) (fun p hp =>
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hx.le (by exact_mod_cast (h p hp).2.1.le) _))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  field_simp
  linarith only [log_count hy h]

lemma split_tail (A : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
    (∑ p ∈ A, 1/(p:ℝ)^2) = (∑ p ∈ A.filter f, 1/(p:ℝ)^2) +
        ∑ p ∈ A.filter (fun p => ¬f p), 1/(p:ℝ)^2 :=
  (sum_filter_add_sum_filter_not A f _).symm

lemma dyadic (k : ℕ) (hy : 512 ≤ Y) (h : ∀ p ∈ A, p.Prime ∧ Y < p ∧ p ≤ 2^k*Y) :
    (∑ p ∈ A, 1/(p:ℝ)^2) ≤ 12/((Y:ℝ)*log Y) := by
  have hl : 0 < log Y := by linarith [log_scale hy]
  induction k generalizing Y A with
  | zero =>
    have he : A = ∅ := eq_empty_of_forall_notMem fun p hp =>
      (h p hp).2.1.not_ge (by simpa using (h p hp).2.2)
    rw [he,sum_empty]
    positivity
  | succ k ih =>
    rw [split_tail A (· ≤ 2*Y)]
    have hv := short_tail (A:=A.filter (· ≤ 2*Y)) hy (by
      intro p hp
      obtain ⟨hp,hh⟩ := mem_filter.mp hp
      exact ⟨(h p hp).1,(h p hp).2.1,hh⟩)
    have he := log_le_log (by positivity : (0:ℝ)<Y)
      (by exact_mod_cast (show Y ≤ 2*Y by omega) : (Y:ℝ) ≤ (↑(2*Y:ℕ):ℝ))
    have hw : ∀ p ∈ A.filter (fun p => ¬p ≤ 2*Y), p.Prime ∧ 2*Y < p ∧ p ≤ 2^k*(2*Y) := by
      intro p hp
      obtain ⟨hp,hh⟩ := mem_filter.mp hp
      exact ⟨(h _ hp).1,by omega,(h _ hp).2.2.trans_eq (by ring)⟩
    have hs := ih (by omega) hw (hl.trans_le he)
    refine (add_le_add hv hs).trans ?_
    refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))).trans_eq ?_
    push_cast
    ring

theorem prime_tail (hy : 512 ≤ Y) (h : ∀ p ∈ A, p.Prime ∧ Y < p) :
    (∑ p ∈ A, 1/(p:ℝ)^2) ≤ 12/((Y:ℝ)*log Y) := by
  refine dyadic (A.sup id) hy ?_
  intro p hp
  refine ⟨(h _ hp).1,(h _ hp).2,?_⟩
  exact (le_sup (f:=id) hp).trans ((Nat.lt_two_pow_self (n:=A.sup id)).le.trans
    (Nat.le_mul_of_pos_right _ (by omega)))


end

end Steps.Returns
