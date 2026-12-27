import Steps.EtaBound
import Steps.AbelLimit

/-! The alternating zeta identity with the first term separated. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def evenCut (n : ℕ) : ℂ := if n%2 = 0 then 1 else 0

def alternate (s : ℂ) := 1 - transform evenCut s

lemma even_moment : Moment evenCut := by
  apply (moment_const 1).major
  exact Eventually.of_forall fun n => by unfold evenCut; split <;> simp

lemma even_transform {s : ℂ} (hs : 1/2 < s.re) :
    transform evenCut s = ∑' n : ℕ, kernel (2*n) s := by
  rw [transform,split_tsum (kernel_summable even_moment hs)]
  have he : ∀ n : ℕ, evenCut (2*n) = 1 := by intro n; simp [evenCut]
  have ho : ∀ n : ℕ, evenCut (2*n+1) = 0 := by
    intro n
    exact if_neg (by omega)
  simp [he,ho]

lemma alternate_nonzero {s : ℂ} (hs : s ∈ disc) : alternate s ≠ 0 := by
  have hl := (disc_geometry hs).1
  have hb : ‖transform evenCut s‖ < 1 := by
    rw [even_transform hl]
    have hm := (even_weight hl).mul_left ‖s‖
    have he : Summable fun n : ℕ => ‖kernel (2*n) s‖ :=
      .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => kernel_bound hl le_rfl (2*n)) hm
    refine (norm_tsum_le_tsum_norm he).trans_lt ((he.tsum_le_tsum
      (fun n => kernel_bound hl le_rfl (2*n)) hm).trans_lt ?_)
    rw [tsum_mul_left]; exact even_small hs
  unfold alternate
  intro h
  rw [← sub_eq_zero.mp h,norm_one] at hb
  exact lt_irrefl _ hb

lemma alternate_zeta {s : ℂ} (hs : 1 < s.re) :
    alternate s = (1-2*(2:ℂ)^(-s))*riemannZeta s := by
  let f := LSeries.term 1 s
  have hf : Summable f := LSeriesSummable_one_iff.mpr hs
  have he : Summable (fun n : ℕ => f (2*n)) :=
    hf.comp_injective (i:=fun n => 2*n) (by intro x y h; dsimp at h; omega)
  have ho : Summable (fun n : ℕ => f (2*n+1)) :=
    hf.comp_injective (i:=fun n => 2*n+1) (by intro x y h; dsimp at h; omega)
  have hf' : ∀ n : ℕ, n ≠ 0 → f n = (n:ℂ)^(-s) := by
    intro n hn
    simp [f,LSeries.term_of_ne_zero hn,Complex.cpow_neg]
  have h0 : f 0 = 0 := by simp [f,LSeries.term_def]
  have eq : (∑' n, f n) = riemannZeta s := LSeries_one_eq_riemannZeta hs
  have ev : (∑' n : ℕ, f (2*n)) = (2:ℂ)^(-s)*riemannZeta s := by
    rw [← eq,← tsum_mul_left]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn,h0]
    rw [hf' _ (by omega),hf' n hn,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,Nat.cast_ofNat]
  have eid : (∑' n : ℕ, kernel (2*n) s) =
      (∑' n : ℕ, f (2*n)) - (∑' n : ℕ, f (2*n+1)) + 1 := by
    have heq : ∀ n, kernel (2*n) s = (f (2*n) - f (2*n+1)) +
        (if n = 0 then 1 else 0) := by
      intro n
      by_cases hn : n = 0
      · simp [hn,kernel,h0,hf' 1 one_ne_zero]
      rw [kernel,if_neg (by omega),if_neg hn,hf' _ (by omega),hf' _ (by omega),add_zero]
    simp_rw [heq]
    rw [(he.sub ho).tsum_add (hasSum_ite_eq (0:ℕ) (1:ℂ)).summable,he.tsum_sub ho,tsum_ite_eq]
  rw [alternate,even_transform (by linarith : 1/2 < s.re),eid,ev]
  rw [split_tsum hf,ev] at eq
  linear_combination eq

end

end Steps.Inverse
