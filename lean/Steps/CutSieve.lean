import Steps.CutError

/-! Remove all additional primes while retaining a relative error. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open DirichletCharacter

def radicalOf (S : Finset ℕ) := ∏ p ∈ S, p
def overhead (S : Finset ℕ) := ∏ p ∈ S, surcharge p

variable {q : ℕ} {s w A c : ℂ} {K : ℝ} {N : ℕ}
  (χ : DirichletCharacter ℂ q)

lemma overhead_ge {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) : 1 ≤ overhead S :=
  by
    simpa only [prod_const_one] using (prod_le_prod
      (s:=S) (f:=fun _ => (1:ℝ)) (g:=surcharge) (fun _ _ => zero_le_one)
      (fun p hp => surcharge_ge (hS p hp)))

def modelError (K : ℝ) (w s : ℂ) (S : Finset ℕ) :=
  K * overhead S * ‖∏ p ∈ S, cutTerm χ s w p‖

lemma model_insert {S : Finset ℕ} {p : ℕ} (hn : p ∉ S) :
    modelError χ K w s (insert p S) =
    surcharge p * modelError χ K w s S * ‖cutTerm χ s w p‖ := by
  rw [modelError,overhead,prod_insert hn,prod_insert hn,norm_mul,modelError,overhead]
  ring

lemma masked_bound (hw : GoodOrder s w) (hK : 0 < K)
    {M : ℕ} (hm : ∀ Y ≥ M, q ∣ Y →
      ‖total (fun i => χ i) s Y - (A + c * (Y:ℂ)^w)‖ ≤ K/(Y:ℝ)*‖(Y:ℂ)^w‖)
    {S : Finset ℕ} (hS : NewFactors q N S) {X : ℕ} (hx : 0 < X) (hX : M ≤ X)
    (hd : q ∣ X) :
    ‖masked χ s S (radicalOf S * X) -
      (A * (∏ p ∈ S, levelTerm χ s p) + c * (∏ p ∈ S, cutTerm χ s w p) * (X:ℂ)^w)‖ ≤
      modelError χ K w s S / (X:ℝ) * ‖(X:ℂ)^w‖ := by
  induction S using Finset.induction_on generalizing X with
  | empty => simpa [modelError,overhead,radicalOf,masked,mask_empty] using hm X hX hd
  | @insert p S hn ih =>
    obtain ⟨hp,hq,_⟩ := hS p (mem_insert_self p S)
    have hS' : NewFactors q N S := fun v hv => hS v (mem_insert_of_mem hv)
    have hs : ∀ v ∈ S, Nat.Prime v := fun v hv => (hS' v hv).1
    have hr : 0 ≤ modelError χ K w s S :=
      mul_nonneg (mul_nonneg hK.le (zero_le_one.trans (overhead_ge hs))) (norm_nonneg _)
    have h1 := ih hS' (Nat.mul_pos hp.pos hx) (hX.trans (Nat.le_mul_of_pos_left X hp.pos))
      (dvd_mul_of_dvd_right hd p)
    have h2 := ih hS' hx hX hd
    have hb := step_error hp hx hr (cut_vector_bound χ hw hp hq) h1 h2
    rw [show radicalOf (insert p S) * X = p * (radicalOf S * X) by
      rw [radicalOf,prod_insert hn,radicalOf,mul_assoc],masked_step χ s hs hp hn,
      mul_left_comm p,prod_insert hn,prod_insert hn,model_insert χ hn]
    rw [mul_div_right_comm (surcharge p * modelError χ K w s S)]
    have he : A * (levelTerm χ s p * ∏ i ∈ S, levelTerm χ s i) +
        c * (cutTerm χ s w p * ∏ i ∈ S, cutTerm χ s w i) * (X:ℂ)^w =
        (A * ∏ i ∈ S, levelTerm χ s i) * (1-atom χ s p) +
        (c * ∏ i ∈ S, cutTerm χ s w i) * ((p:ℂ)^w-atom χ s p) * (X:ℂ)^w := by
      unfold levelTerm cutTerm
      ring
    rw [he]
    exact hb

end

end Steps.Inverse
