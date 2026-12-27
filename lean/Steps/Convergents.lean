import Steps.Quartet
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! A continued-fraction restriction for the finite pair search. -/

namespace Steps.Quartet

open Nat

noncomputable def ratio (A B : ℕ) : ℝ :=
  Real.sqrt ((A : ℝ) * (B : ℝ)) / (B : ℝ)

lemma approximation {A B s t v : ℕ} (hb : 0 < B) (ht : 0 < t) (hv : 0 < v)
    (he : A*t^2+v = B*s^2) :
    0 < (s : ℝ) / t - ratio A B ∧
    ((s : ℝ) / t - ratio A B) * (2 * (t : ℝ)^2) * Real.sqrt ((A : ℝ)*B) < (v : ℝ) := by
  let w := (B : ℝ) * s
  let z := Real.sqrt ((A : ℝ)*B) * t
  have hb' : 0 < (B : ℝ) := by positivity
  have ht' : 0 < (t : ℝ) := by positivity
  have hv' : 0 < (v : ℝ) := by positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have he' : (A : ℝ)*t^2+v = (B : ℝ)*s^2 := by exact_mod_cast he
  have hdiff : w^2-z^2 = (B : ℝ)*v := by
    unfold w z
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [congrArg (fun r : ℝ => (B : ℝ) * r) he']
  have hd : z < w := by nlinarith [mul_pos hb' hv']
  have ha : (s : ℝ)/t - ratio A B = (w-z)/((B : ℝ)*t) := by
    unfold ratio w z
    rw [div_sub_div _ _ ht'.ne' hb'.ne']
    ring
  rw [ha]
  refine ⟨div_pos (sub_pos.mpr hd) (by positivity), ?_⟩
  have hu : (w-z) * 2 * z < (B : ℝ)*v := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hd.ne')]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  unfold z at hu
  nlinarith only [mul_lt_mul_of_pos_right hu ht']

theorem convergent_required {A B s t v : ℕ} (hb : 0 < B) (ht : 0 < t) (hv : 0 < v)
    (he : A*t^2+v = B*s^2) (hc : t.Coprime s) (hbig : v^2 ≤ A*B) :
    ∃ i : ℕ, (s : ℚ)/t = (ratio A B).convergent i := by
  obtain ⟨hp, hu⟩ := approximation hb ht hv he
  have hm : (v : ℝ) ≤ Real.sqrt ((A : ℝ)*B) := Real.le_sqrt_of_sq_le (by exact_mod_cast hbig)
  have hd : ((s : ℚ)/t).den = t := by
    have hh := Rat.den_div_eq_of_coprime (a := (s : ℤ)) (b := (t : ℤ))
      (by exact_mod_cast ht) (by simpa using hc.symm)
    rw [Int.cast_natCast, Int.cast_natCast] at hh
    exact Int.ofNat_inj.mp hh
  apply Real.exists_rat_eq_convergent
  rw [hd, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, abs_sub_comm,
    abs_of_pos hp, lt_div_iff₀ (by positivity)]
  apply lt_of_not_ge
  intro hh
  exact hu.not_ge (hm.trans (le_mul_of_one_le_left (by positivity) hh))

def PairVisits : Prop :=
  ∀ g v A B t s : ℕ, SF A → SF B → A.Coprime B → t.Coprime s → 0 < t → 0 < s →
    A ≤ cutoff (g*v) → B ≤ cutoff (g*v) → A / A.gcd g ∣ t → B / B.gcd g ∣ s →
    A*t^2 + v = B*s^2 → Domain g v (A*t^2) →
    (A*B < v^2 ∨ ∃ i : ℕ, (s : ℚ)/t = (ratio A B).convergent i) →
    Clean g (A*t^2-v) → Clean g (A*t^2+2*v) → Hit g v (A*t^2)

theorem pair_visits : PairChecks ↔ PairVisits := by
  constructor
  · intro h g v A B t s hA hB hab hts ht hs ha hb hv hw he hd _
    exact h g v A B t s hA hB hab hts ht hs ha hb hv hw he hd
  intro h g v A B t s hA hB hab hts ht hs ha hb hv hw he hd
  apply h g v A B t s hA hB hab hts ht hs ha hb hv hw he hd
  exact (lt_or_ge (A*B) (v^2)).imp_right (convergent_required hB.1 ht hd.2.1 he hts)

theorem four_iff (h : SupportReal) : Exact ↔ PairVisits ∧ TailChecks :=
  (exact_iff (support_of_real h)).trans (and_congr_left' pair_visits)

theorem four_minimum (h : SupportReal) (hb : PairVisits) (ht : TailChecks) :
    IsLeast {d : ℕ | Fits 2 4 d} 36 ∧
    (∀ N : ℕ, 0 < N → (Progression 2 4 N 36 ↔ N = 36)) := by
  have he := (four_iff h).mpr ⟨hb,ht⟩
  exact ⟨least he, fun N hn => by simpa using he N 36 hn (by decide) le_rfl⟩

end Steps.Quartet
