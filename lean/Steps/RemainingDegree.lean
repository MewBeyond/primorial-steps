import Steps.LiftDirection

/-! Even a nongeneric lift leaves many distinct simple factors after taking the radical. -/

namespace Steps.Lifting

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors
open UniqueFactorizationMonoid EuclideanDomain

lemma derivative_nonzero {Y : ℚ[X]} (hy : 0 < Y.natDegree) : derivative Y ≠ 0 := by
  intro h
  have hh := coeff_derivative Y (Y.natDegree-1)
  rw [h,coeff_zero,Nat.sub_add_cancel hy,coeff_natDegree] at hh
  have hn := leadingCoeff_ne_zero.mpr (show Y ≠ 0 by intro he;rw [he,natDegree_zero] at hy;omega)
  exact (mul_ne_zero hn (by positivity)) hh.symm

lemma cost_derivative {P Y G : ℚ[X]} {k : ℕ} (hk : 1 ≤ k) (hp : P.Separable)
    (hg : P.comp Y = P^k*G) : P^(k-1)*divRadical G ∣ derivative Y := by
  have hc : IsCoprime (P.comp Y) ((derivative P).comp Y) :=
    ((separable_def P).mp hp).map (compRingHom Y)
  have h₁ : P^(k-1)*divRadical G ∣ P.comp Y := by
    rw [hg]
    exact mul_dvd_mul (pow_dvd_pow P (by omega)) (divRadical_dvd_self _)
  apply (hc.of_isCoprime_of_dvd_left h₁).dvd_of_dvd_mul_right
  rw [← derivative_comp,hg,derivative_mul,derivative_pow]
  refine dvd_add (mul_dvd_mul ?_ (divRadical_dvd_self _))
    (mul_dvd_mul (pow_dvd_pow _ (by omega)) (divRadical_dvd_derivative _))
  exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

lemma residue_degree {P Y G : ℚ[X]} {k : ℕ} (hk : 1 ≤ k)
    (hp : P.Separable) (hd : 2 ≤ P.natDegree) (hy : 3 ≤ Y.natDegree)
    (hg : P.comp Y = P^k*G) :
    2 ≤ (radical G).natDegree ∧ (radical G).natDegree ≤
      P.natDegree * Y.natDegree-k*P.natDegree := by
  have hn : P.comp Y ≠ 0 := by
    intro e
    have h : 0 < (P.comp Y).natDegree := by rw [natDegree_comp];positivity
    rw [e,natDegree_zero] at h
    omega
  have h₀ : P ≠ 0 := by intro e;rw [e,natDegree_zero] at hd;omega
  rw [hg] at hn
  have hG := right_ne_zero_of_mul hn
  have he := congrArg natDegree hg
  rw [natDegree_comp,natDegree_mul (pow_ne_zero _ h₀) hG,natDegree_pow] at he
  have hj := congrArg natDegree (radical_mul_divRadical (a := G))
  rw [natDegree_mul radical_ne_zero (divRadical_ne_zero hG)] at hj
  have ht := (natDegree_le_of_dvd (cost_derivative hk hp hg)
    (derivative_nonzero (by omega))).trans_lt (natDegree_derivative_lt (by omega))
  rw [natDegree_mul (pow_ne_zero _ h₀) (divRadical_ne_zero hG),natDegree_pow,
    Nat.sub_mul,one_mul] at ht
  have hh : k*P.natDegree ≥ P.natDegree := Nat.le_mul_of_pos_left _ hk
  have hr : P.natDegree+Y.natDegree+1 ≤ P.natDegree*Y.natDegree := by nlinarith
  omega

end Steps.Lifting
