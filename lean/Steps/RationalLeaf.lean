import Steps.LeafCoprime

/-! Save the branch G=1 only, reducing the degree by a factor of r. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting

lemma common_leaf {G T W : ℚ[X]} {r k : ℕ}
    (ht : X^r-1 = (X-1)*T) (hw : G-1 = (X-1)^k*W) (hc : IsCoprime W T)
    (hg : (X^r-1)^k ∣ G^r-1) :
    (X^r-1)^k*W ∣ G^r-1 := by
  obtain ⟨A,ha⟩ := hg
  obtain ⟨B,hb⟩ := factor_one (P := X^r-1) (by simp)
  have he := congrArg (fun P : ℚ[X] => P.comp G) hb
  simp only [sub_comp,pow_comp,X_comp,one_comp,mul_comp] at he
  rw [ha,ht,mul_pow,hw,mul_assoc,mul_assoc] at he
  have h₁ := mul_left_cancel₀ (pow_ne_zero k X_ne) he
  have h₂ : W ∣ A := (hc.pow_right (n := k)).dvd_of_dvd_mul_left (by rw [h₁];exact dvd_mul_right ..)
  rw [ha]
  exact mul_dvd_mul (dvd_refl _) h₂

lemma degree_minus (G : ℚ[X]) : (G-1).natDegree = G.natDegree := by
  simpa only [C_1] using (natDegree_sub_C (p := G) (a := (1:ℚ)))

theorem rational_leaf {r k : ℕ} {S : ℚ[X]} (hr : 0 < r) (hk : 0 < k)
    (h : Kernel r (k-1) S) :
    ∃ W : ℚ[X], W.natDegree = (r-1)*(k-1) ∧ W.Separable ∧
      (X^r-1)^k*W ∣ (inner r S)^r-1 := by
  obtain ⟨T,hT,hc⟩ := geometric hr
  obtain ⟨c,hc',hd⟩ := inside hr h
  obtain ⟨_,he,hn,h₁,h₂⟩ := inner_facts hr h
  rw [Nat.sub_add_cancel hk] at h₂
  have hh : derivative (inner r S-1) = (X-1)^(k-1)*(C c*T^(k-1)) := by
    rw [derivative_sub,derivative_one,hd,hT,mul_pow]
    ring
  obtain ⟨W,hw,hz⟩ := strip_one hk (by rw [eval_sub,he,eval_one,sub_self]) hh
  have hp := (coprime_leaf hT hc h₁).of_isCoprime_of_dvd_left
    (show W ∣ inner r S-1 by rw [hw];exact dvd_mul_left ..)
  refine ⟨W,?_,separable_leaf hc' hp hz,common_leaf hT hw hp h₂⟩
  have hv : W ≠ 0 := by
    intro ht
    rw [ht,mul_zero] at hw
    have h' := congrArg natDegree hw
    rw [degree_minus,hn,natDegree_zero] at h'
    omega
  have hm := congrArg natDegree hw
  rw [degree_minus,hn,natDegree_mul (pow_ne_zero k X_ne) hv,natDegree_pow,
    degree_minus,natDegree_X,mul_one] at hm
  rw [Nat.sub_mul,one_mul]
  omega

end Steps.Tree
