import Steps.CutMoments
import Steps.CutExpansion

/-! A fixed enlarged conductor for all later truncations at a given point. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open DirichletCharacter

lemma germ_nonexceptional {q : ℕ} (u : ℕ → ℂ)
    (h : pref u q = 0 → firstMoment u q = 0) (s : ℂ)
    (h0 : germ (Ico 1 (q+1)) u s 0 = 0) :
    deriv (germ (Ico 1 (q+1)) u s) 0 = 0 := by
  have hd := (germ_deriv (Ico 1 (q+1)) u s 0 (by simp)).deriv
  have hu : pref u q = 0 := by simpa [germ,pref] using h0
  rw [hd]
  calc
    _ = -s * firstMoment u q := by
      rw [firstMoment,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp
      ring
    _ = 0 := by rw [h hu,mul_zero]

def Prepared {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  pref (fun i => χ i) q = 0 → firstMoment (fun i => χ i) q = 0

lemma prepared_expansion {q : ℕ} (hq : 0 < q) {χ : DirichletCharacter ℂ q} (hp : Prepared χ)
    {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1) :
    ∃ w : ℂ, GoodOrder s w ∧ ∃ A c : ℂ, c ≠ 0 ∧ ∃ K : ℝ, 0 < K ∧
      CutModel q (fun i => χ i) s A c w K :=
  cut_expansion hq (fun i => χ i) (by simp) (fun i n => by simp [Nat.cast_add,Nat.cast_mul])
    hl hr (germ_nonexceptional _ hp _)

theorem prepare_level {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∃ Q : ℕ, 0 < Q ∧ q ∣ Q ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ Q → N ≤ p) ∧
      ∃ ξ : DirichletCharacter ℂ Q, Prepared ξ ∧
        ∀ i : ℕ, i.Coprime Q → ξ i = χ i := by
  let b := N.factorial*q
  have hb : 0 < b := Nat.mul_pos (Nat.factorial_pos _) (NeZero.pos _)
  haveI : NeZero b := ⟨hb.ne'⟩
  have hd : q ∣ b := dvd_mul_left _ _
  let ψ := changeLevel hd χ
  obtain ⟨p,_,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod (isUnit_one (M:=ZMod b)) b
  have hv : ψ p = 1 := by rw [he,map_one]
  have hd' : b ∣ p*b := dvd_mul_left _ _
  refine ⟨p*b,Nat.mul_pos hp.pos hb,hd.trans hd',?_,
    changeLevel hd' ψ,lift_moments ψ hp hv,?_⟩
  · intro v hpr hn
    by_contra! h
    exact hn (((Nat.dvd_factorial hpr.pos h.le).trans (dvd_mul_right _ q)).trans hd')
  · intro i hi
    have hi' : i.Coprime b := hi.of_dvd_right hd'
    rw [lift_value hd' ψ hi]
    exact lift_value hd χ hi'

end

end Steps.Inverse
