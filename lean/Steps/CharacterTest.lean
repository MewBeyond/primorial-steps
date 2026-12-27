import Steps.AllClasses
import Steps.ZeroCriterion

/-! Exact character projection of the class sums, including primes dividing
    the enlarged modulus. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope Steps.Slope.Race
open scoped ArithmeticFunction.vonMangoldt

open scoped LSeries.notation
open DirichletCharacter

lemma lift_value {q b i : ℕ} (hd : q ∣ b) (χ : DirichletCharacter ℂ q) (h : i.Coprime b) :
    changeLevel hd χ i = χ i := by
  have hu := (ZMod.isUnit_iff_coprime i b).mpr h
  have he := χ.changeLevel_eq_cast_of_dvd hd hu.unit
  rw [IsUnit.unit_spec,ZMod.cast_natCast hd] at he
  exact he

lemma one_coefficient {q b j i : ℕ} (hb : 0 < b) (hd : q ∣ b) (χ : DirichletCharacter ℂ q)
    (hj : j ∈ units b) (hi : 0 < i) :
    (∑ r ∈ units b, χ r * ((if j*i ≡ r [MOD b] then Λ i else 0 : ℝ) : ℂ)) =
      χ j * (changeLevel hd χ i * (Λ i : ℂ)) := by
  by_cases hc : i.Coprime b
  · obtain ⟨r,h1,h2,_,he⟩ := positive_rep hb (Nat.mul_pos (mem_units.mp hj).1 hi)
    have hc' := Nat.coprime_mul_iff_left.mpr ⟨(mem_units.mp hj).2.2,hc⟩
    have hr := mem_units.mpr ⟨h1,h2,show r.Coprime b from he.gcd_eq.trans hc'.gcd_eq_one⟩
    rw [sum_eq_single_of_mem r hr]
    · have ht := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (he.of_dvd hd)
      rw [if_pos he.symm,lift_value hd χ hc,ht,Nat.cast_mul,map_mul,mul_assoc]
    · intro r' hr' hn
      have h : ¬ j*i ≡ r' [MOD b] := fun hs => hn (eq_unit hr' hr (he.trans hs).symm)
      simp [h]
  · have he : changeLevel hd χ i = 0 :=
      (changeLevel hd χ).map_nonunit (mt (ZMod.isUnit_iff_coprime i b).mp hc)
    rw [he,zero_mul,mul_zero]
    refine sum_eq_zero fun r hr => ?_
    have hx : ¬ j*i ≡ r [MOD b] := fun h => hc (pair_coprime (mem_units.mp hr).2.2 h).2
    simp [hx]

theorem project_classes {q b : ℕ} (hb : 0 < b) (hd : q ∣ b) (χ : DirichletCharacter ℂ q)
    (n : ℕ) :
    combined χ b (↗(changeLevel hd χ) * ↗Λ) n =
      ∑ r ∈ units b, χ r * (amount b r n : ℂ) := by
  simp only [combined,pref,amount,piece,Complex.ofReal_sum,mul_sum,Pi.mul_apply]
  rw [sum_comm (s:=units b) (t:=units b)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  exact (one_coefficient hb hd χ hj (mem_Ico.mp hi).1).symm

theorem projected_moment {τ : Line} {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ)
    {q b : ℕ} (hb : 0 < b) (hd : q ∣ b) (χ : DirichletCharacter ℂ q)
    (hm : Beyond τ (loss κ b)) :
    ∃ μ, Beyond τ (err (combined χ b (↗(changeLevel hd χ) * ↗Λ)) μ) := by
  refine ⟨∑ r ∈ units b, χ r * (↑(rate b / b) : ℂ),
    (classes_moment hk hb hm).major (Eventually.of_forall fun n => ?_)⟩
  have he : err (combined χ b (↗(changeLevel hd χ) * ↗Λ))
      (∑ r ∈ units b, χ r * (↑(rate b / b) : ℂ)) n =
      ∑ r ∈ units b, χ r * (centered b r n : ℂ) := by
    rw [err,project_classes hb hd,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [centered,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem least_step_converse {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ)
    {q : ℕ} [NeZero q] (h : ∀ b, 0 < b → q ∣ b → Moment (loss κ b)) :
    RightFree q := by
  exact analytic_converse fun χ b hb hd => projected_moment hk hb hd χ (h b hb hd)

end

end Steps.Inverse
