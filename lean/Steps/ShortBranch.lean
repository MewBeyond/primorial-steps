import Steps.ShortData

/-! Recover the exact inner polynomial and the separable branch from the tests. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing
open Steps.Coeffs
open UniqueFactorizationMonoid

lemma zero_initial {V : ℚ[X]} (h : derivative V = 0) (hz : V.eval 0 = 0) : V = 0 := by
  rw [eq_C_of_derivative_eq_zero h,coeff_zero_eq_eval_zero,hz,C_0]

lemma inner_unique {G Z : ℚ[X]} {s a c : ℚ} {r k : ℕ}
    (hg : G.eval 0 = 0) (hg' : G.eval 1 = 1) (hc : c ≠ 0)
    (hd : derivative G = C c*(X^r-1)^k)
    (hz : Z.eval 0 = 0) (hz' : Z.eval 1 = s)
    (hv : derivative Z = C a*(X^r-1)^k) : Z = C s*G := by
  have h : C c*Z-C a*G = 0 := by
    apply zero_initial
    · rw [derivative_sub,derivative_mul,derivative_mul,derivative_C,derivative_C,hd,hv]
      ring
    simp [hg,hz]
  have he := congrArg (fun V : ℚ[X] => V.eval 1) h
  simp only [eval_sub,eval_mul,eval_C,hg',hz',mul_one,eval_zero] at he
  rw [← sub_eq_zero.mp he,map_mul] at h
  apply mul_left_cancel₀ (C_ne_zero.mpr hc)
  rw [← mul_assoc]
  exact sub_eq_zero.mp h

lemma leaf_identity {r k : ℕ} {s a : ℤ} {f : List ℤ} {S : ℚ[X]}
    (hr : 0 < r) (hk : 0 < k) (hs : Kernel r (k-1) S)
    (hz : raw 0 (times (power (minusOne 1) k) f) = -s)
    (hd : diff (times (power (minusOne 1) k) f) = times [a] (power (minusOne r) (k-1))) :
    (X-1)^k*poly f = C (s:ℚ)*(inner r S-1) := by
  have h₀ := evaluated 0 (times (power (minusOne 1) k) f)
  rw [product,powers,shift,pow_one,hz,Int.cast_neg,Int.cast_zero] at h₀
  have h := congrArg poly hd
  rw [differentiated,product,product,powers,powers,shift,shift,pow_one,single] at h
  obtain ⟨hg,hg',_⟩ := inner_facts hr hs
  obtain ⟨c,hc,hv⟩ := inside hr hs
  let Z := C (s:ℚ)+(X-1)^k*poly f
  have hp : Z.eval 0 = 0 := by unfold Z;rw [eval_add,eval_C,h₀,add_neg_cancel]
  have hq : Z.eval 1 = (s:ℚ) := by simp [Z,zero_pow hk.ne']
  have ht : derivative Z = C (a:ℚ)*(X^r-1)^(k-1) := by
    unfold Z
    rw [derivative_add,derivative_C,zero_add,h]
  have he := inner_unique hg hg' hc hv hp hq ht
  unfold Z at he
  linear_combination he

lemma use_branch {r k : ℕ} {s : ℤ} {f : List ℤ} {S : ℚ[X]}
    (hr : 0 < r) (hk : 0 < k) (hs : Kernel r (k-1) S)
    (h₀ : s ≠ 0) (h : (X-1)^k*poly f = C (s:ℚ)*(inner r S-1)) :
    (poly f).Separable ∧ (X^r-1)^k*poly f ∣ (inner r S)^r-1 := by
  obtain ⟨T,hg,hg'⟩ := geometric hr
  obtain ⟨c,hc,he⟩ := inside hr hs
  obtain ⟨_,h₁,_,h₂,_⟩ := inner_facts hr hs
  have hd : derivative (inner r S-1) = (X-1)^(k-1)*(C c*T^(k-1)) := by
    rw [derivative_sub,derivative_one,he,hg,mul_pow]
    ring
  obtain ⟨V,hv,hv'⟩ := strip_one hk (by rw [eval_sub,h₁,eval_one,sub_self]) hd
  have hs' : (s:ℚ) ≠ 0 := by exact_mod_cast h₀
  rw [hv,mul_left_comm] at h
  have heq := mul_left_cancel₀ (pow_ne_zero k X_ne) h
  have ht := (coprime_leaf hg hg' h₂).of_isCoprime_of_dvd_left
    (show V ∣ inner r S-1 by rw [hv];exact dvd_mul_left ..)
  have hsep := separable_leaf hc ht hv'
  have hi := (inner_facts hr hs).2.2.2.2
  rw [Nat.sub_add_cancel hk] at hi
  rw [heq]
  have hu : C (s:ℚ)*V ∣ V := by
    refine ⟨C (s:ℚ)⁻¹,?_⟩
    rw [mul_right_comm,← C_mul,mul_inv_cancel₀ hs',C_1,one_mul]
  refine ⟨((separable_C _).mpr (isUnit_iff_ne_zero.mpr hs')).mul hsep (unit_constant _ hs'),?_⟩
  exact (mul_dvd_mul (dvd_refl _) hu).trans (common_leaf hg hv ht hi)

end Steps.Tree
