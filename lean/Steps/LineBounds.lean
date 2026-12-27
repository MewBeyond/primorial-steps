import Steps.LineZeros

/-! A lower bound from any one visible zero and the simultaneous upper bound. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
open DirichletCharacter Steps.Contour

variable {κ : ℕ → ℕ → ℕ} {b : ℕ} {T : Set ℝ} {S : Set ℕ}

lemma Fits.bounded (h : Fits κ b T) : BddBelow T :=
  ⟨1/2,fun _ ht => (h.1 _ ht).1⟩

lemma Fits.nonempty (h : Fits κ b T) (hk : OrderOK κ) (hb : 0 < b) : T.Nonempty :=
  ⟨3,h.2 2 (by norm_num) (power_difference hk hb (by norm_num)) 3 (by norm_num)⟩

lemma Fits.above (h : Fits κ b T) (hk : OrderOK κ) (hb : 0 < b)
    (hs : b ∈ S) {σ : ℝ} (hu : edge S < σ) : σ ∈ T := by
  obtain ⟨t,ht,hσ⟩ := exists_between hu
  refine h.2 t ((edge_lower S).trans ht.le) ?_ σ hσ
  rcases lt_or_ge (edge S) 1 with h1|h1
  · haveI : NeZero b := ⟨hb.ne'⟩
    let τ : Line := ⟨edge S,edge_lower S,h1⟩
    exact subpower_difference hk hb (right_prime_estimate (free_of_edge hs (τ:=τ) le_rfl)) ht
  exact power_difference hk hb (h1.trans_lt ht)

lemma Fits.upper (h : Fits κ b T) (hk : OrderOK κ) (hb : 0 < b) (hs : b ∈ S) :
    sInf T ≤ edge S :=
  le_of_forall_gt_imp_ge_of_dense fun _ hσ =>
    csInf_le h.bounded (h.above hk hb hs hσ)

lemma Fits.lower (h : Fits κ b T) (hk : OrderOK κ) (hb : 0 < b) :
    1/2 ≤ sInf T :=
  le_csInf (h.nonempty hk hb) fun _ ht => (h.1 _ ht).1

lemma Fits.visible (h : Fits κ b T) (hk : OrderOK κ) (hb : 0 < b)
    {q : ℕ} [NeZero q] (hd : q ∣ b) (χ : DirichletCharacter ℂ q) {z : ℂ}
    (hu : z.re < 1) (hz : LFunction χ z = 0) (hcut : truncation χ b z ≠ 0) :
    z.re ≤ sInf T := by
  apply le_csInf (h.nonempty hk hb)
  intro t ht
  by_contra! hl
  haveI : NeZero b := ⟨hb.ne'⟩
  let τ : Line := ⟨t,(h.1 t ht).1,hl.trans hu⟩
  obtain ⟨μ,hμ⟩ := projected_moment hk hb hd χ ((h.1 t ht).2 τ rfl)
  have hs : z ≠ 1 := fun he => by simp [he] at hu
  apply detects_zero χ (changeLevel hd χ) μ hμ hl hu hcut
  rw [LFunction_changeLevel hd χ (Or.inr hs),hz,zero_mul]

end

end Steps.Inverse
