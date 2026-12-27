import Steps.ReturnTail
import Steps.SieveAP
import Steps.Primorial

/-! For a shift divisible by the small prime squares every disagreement has a large witness. -/

namespace Steps.Returns

open Finset Filter Steps.Sieve
open scoped Classical BigOperators

noncomputable section

variable {m n p q s t X Y U V H D i j r : ℕ} {c δ : ℝ}

def stride (Y : ℕ) := primorial Y ^ 2

def large (Y U : ℕ) := (Icc 1 U).filter (fun p => p.Prime ∧ Y < p)

def changes (X t : ℕ) := ((range X).filter
  (fun i => ¬(Squarefree (i+1) ↔ Squarefree (t+(i+1))))).card

def mark (p n : ℕ) : ℝ := if p^2 ∣ n then 1 else 0

lemma mark_nonneg (p n : ℕ) : 0 ≤ mark p n := by unfold mark;split <;> simp

lemma clean_stride (hp : p.Prime) (hy : Y < p) : (p^2).Coprime (stride Y) := by
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.pow_right
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨q,hq,he⟩ := (hp.prime.dvd_finset_prod_iff (fun i => i)).mp hd
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  exact hy.not_ge (((Nat.prime_dvd_prime_iff_eq hp hq').mp he).trans_le
    (Nat.le_of_lt_succ (mem_range.mp hq)))

lemma differs (hm : 0 < m) (hx : m ≤ U)
    (h : ∀ p : ℕ, p.Prime → p ≤ Y → (p^2 ∣ m ↔ p^2 ∣ n))
    (he : ¬Squarefree m) (hf : Squarefree n) :
    1 ≤ ∑ p ∈ large Y U.sqrt, mark p m := by
  rw [Nat.squarefree_iff_prime_squarefree] at he
  push_neg at he
  obtain ⟨p,hp,hd⟩ := he
  rw [← pow_two] at hd
  have hg : Y < p := by
    by_contra! hv
    exact Nat.squarefree_iff_prime_squarefree.mp hf p hp (by
      rw [← pow_two];exact (h _ hp hv).mp hd)
  have ha : p ∈ large Y U.sqrt := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_sqrt'.mpr ((Nat.le_of_dvd hm hd).trans hx)⟩,hp,hg⟩
  exact le_trans (by rw [mark,if_pos hd] : 1 ≤ mark p m)
    (single_le_sum (f:=fun q => mark q m) (fun _ _ => mark_nonneg _ _) ha)

lemma mismatch (hn : 0 < n) (hu : t+n ≤ U) (ht : stride Y ∣ t) :
    (if ¬(Squarefree n ↔ Squarefree (t+n)) then (1:ℝ) else 0) ≤
      (∑ p ∈ large Y U.sqrt, mark p n) + ∑ p ∈ large Y U.sqrt, mark p (t+n) := by
  have h (p) (hp : Nat.Prime p) (hy : p ≤ Y) : p^2 ∣ t+n ↔ p^2 ∣ n :=
    Nat.dvd_add_right ((pow_dvd_pow_of_dvd (prime_dvd_primorial hp hy) 2).trans ht)
  have hp (m) : 0 ≤ ∑ p ∈ large Y U.sqrt, mark p m := sum_nonneg fun _ _ => mark_nonneg _ _
  split
  · next he =>
    by_cases hf : Squarefree n
    · have hh : ¬Squarefree (t+n) := fun hh => he (iff_of_true hf hh)
      exact le_add_of_nonneg_of_le (hp _) (differs (by omega) hu h hh hf)
    have hh : Squarefree (t+n) := Classical.byContradiction fun hh => he (iff_of_false hf hh)
    exact le_add_of_le_of_nonneg
      (differs hn (by omega) (fun p hp hy => (h p hp hy).symm) hf hh) (hp _)
  exact add_nonneg (hp _) (hp _)


end

end Steps.Returns
