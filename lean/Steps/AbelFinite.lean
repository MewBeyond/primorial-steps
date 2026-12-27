import Steps.Truncation
import Steps.AbelWindow

/-! Summation by parts for finitely many dilated coefficient sums. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope

def pref (f : ℕ → ℂ) (n : ℕ) := ∑ v ∈ Ico 1 (n+1), f v

def combined {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ j ∈ units b, χ j * pref f (n/j)

def err (A : ℕ → ℂ) (μ : ℂ) (n : ℕ) := A n - μ * (n : ℂ)

lemma pref_as_filter (f : ℕ → ℂ) {j n N : ℕ} (hj : 0 < j) (hn : n ≤ N) :
    pref f (n/j) = ∑ v ∈ Ico 1 (N/j+1), if j*v ≤ n then f v else 0 := by
  rw [pref,← sum_filter]
  refine sum_congr ?_ (by intros; rfl)
  ext v
  simp only [mem_filter, mem_Ico, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hj]
  rw [mul_comm j v]
  omega

lemma kernel_tail (s : ℂ) {N k : ℕ} (hk : 0 < k) (hu : k ≤ N) :
    (∑ n ∈ Ico 1 (N+1), if k ≤ n then kernel n s else 0) =
      (k : ℂ)^(-s) - (↑(N+1) : ℂ)^(-s) := by
  rw [← sum_filter,show (Ico 1 (N+1)).filter (fun n => k ≤ n) = Ico k (N+1) by
    ext n; simp only [mem_filter,mem_Ico]; omega]
  have h := sum_Ico_sub (fun n : ℕ => (n : ℂ)^(-s)) (show k ≤ N+1 by omega)
  rw [← neg_sub,← h,← sum_neg_distrib]
  refine sum_congr rfl fun n hn => ?_
  have : n ≠ 0 := by have := mem_Ico.mp hn; omega
  rw [kernel,if_neg this,neg_sub]

lemma dilated (f : ℕ → ℂ) (s : ℂ) (N j : ℕ) (hj : 0 < j) :
    pref (fun n => pref f (n/j) * kernel n s) N =
      (j : ℂ)^(-s) * total f s (N/j) - pref f (N/j) * (↑(N+1) : ℂ)^(-s) := by
  unfold pref
  rw [total,mul_sum,sum_mul,← sum_sub_distrib]
  calc
    _ = ∑ n ∈ Ico 1 (N+1), ∑ v ∈ Ico 1 (N/j+1),
          f v * (if j*v ≤ n then kernel n s else 0) := by
      refine sum_congr rfl fun n hn => ?_
      have hd := pref_as_filter f hj (Nat.le_of_lt_succ (mem_Ico.mp hn).2)
      rw [pref] at hd
      dsimp only
      rw [hd,sum_mul]
      exact sum_congr rfl fun i _ => by split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      have h0 := mem_Ico.mp hv
      have hu := (Nat.le_div_iff_mul_le hj).mp (Nat.le_of_lt_succ h0.2)
      rw [mul_comm] at hu
      rw [← mul_sum,kernel_tail s (Nat.mul_pos hj h0.1) hu,nat_mul_cpow]
      ring

lemma linear (s : ℂ) (N : ℕ) :
    pref (fun n => (n : ℂ) * kernel n s) N =
      total 1 s N - (N : ℂ) * (↑(N+1) : ℂ)^(-s) := by
  have h : ∀ n, pref (1 : ℕ → ℂ) n = (n : ℂ) := by simp [pref]
  simpa only [h,Nat.div_one,Nat.cast_one,Complex.one_cpow,one_mul] using
    dilated 1 s N 1 (by decide)

theorem finite_transform {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℕ) (f : ℕ → ℂ)
    (μ s : ℂ) (N : ℕ) :
    pref (fun n => err (combined χ b f) μ n * kernel n s) N =
      (∑ j ∈ units b, χ j * (j : ℂ)^(-s) * total f s (N/j)) -
        μ * total 1 s N - err (combined χ b f) μ N * (↑(N+1) : ℂ)^(-s) := by
  have he : pref (fun n => combined χ b f n * kernel n s) N =
      (∑ j ∈ units b, χ j * (j : ℂ)^(-s) * total f s (N/j)) -
        combined χ b f N * (↑(N+1) : ℂ)^(-s) := by
    simp only [pref,combined,sum_mul]
    rw [sum_comm,← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h := dilated f s N j (mem_units.mp hj).1
    unfold pref at h
    simp only [mul_assoc,← mul_sum,h]
    ring
  calc
    _ = pref (fun n => combined χ b f n * kernel n s) N -
        μ * pref (fun n => (n : ℂ) * kernel n s) N := by
        simp only [err,pref,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
    _ = _ := by rw [he,linear,err]; ring

end

end Steps.Inverse
