import Steps.CutMask
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Inducing at a split prime eliminates the exceptional order one. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open DirichletCharacter

def firstMoment (u : ℕ → ℂ) (n : ℕ) := ∑ j ∈ Ico 1 (n+1), (j:ℂ)*u j

lemma periodic_sums {q : ℕ} (u : ℕ → ℂ) (hp : ∀ i n, u (i+q*n) = u i) (p : ℕ) :
    pref u (p*q) = p * pref u q ∧
    (pref u q = 0 → firstMoment u (p*q) = p * firstMoment u q) := by
  induction p with
  | zero => simp [pref,firstMoment]
  | succ p ih =>
    have he (f : ℕ → ℂ) : (∑ j ∈ Ico 1 ((p+1)*q+1), f j) =
        (∑ j ∈ Ico 1 (p*q+1), f j) + ∑ j ∈ Ico 1 (q+1), f (j+q*p) := by
      rw [sum_Ico_add' f 1 (q+1) (q*p),show 1+q*p=p*q+1 by ring,
          show q+1+q*p=(p+1)*q+1 by ring]
      exact (sum_Ico_consecutive f (by omega) (by nlinarith)).symm
    constructor
    · change (∑ j ∈ Ico 1 ((p+1)*q+1), u j) = _
      rw [he u]
      simp only [hp,Nat.cast_succ]
      change pref u (p*q) + pref u q = _
      rw [ih.1]
      ring
    intro hu
    change (∑ j ∈ Ico 1 ((p+1)*q+1), (j:ℂ)*u j) = _
    rw [he (fun j => (j:ℂ)*u j)]
    have hm : (∑ j ∈ Ico 1 (q+1), (↑(j+q*p):ℂ)*u (j+q*p)) = firstMoment u q := by
      simp only [hp,Nat.cast_add,add_mul,sum_add_distrib,← mul_sum]
      change firstMoment u q + _ * pref u q = _
      rw [hu,mul_zero,add_zero]
    rw [hm]
    change firstMoment u (p*q) + _ = _
    rw [ih.2 hu,Nat.cast_succ]
    ring

variable {q p : ℕ} (χ : DirichletCharacter ℂ q)

lemma lift_split (hp : p.Prime) (i : ℕ) :
    changeLevel (dvd_mul_left q p) χ i = if p ∣ i then 0 else χ i := by
  by_cases hi : i.Coprime (p*q)
  · rw [lift_value _ _ hi,if_neg]
    exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hi).1.symm)
  rw [(changeLevel (dvd_mul_left q p) χ).map_nonunit
    (mt (ZMod.isUnit_iff_coprime _ _).mp hi)]
  split
  · rfl
  next hv =>
    have hc : ¬ i.Coprime q := fun h => hi (Nat.coprime_mul_iff_right.mpr
      ⟨(hp.coprime_iff_not_dvd.mpr hv).symm,h⟩)
    exact (χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hc)).symm

lemma lift_moments (hp : p.Prime) (hv : χ p = 1) :
    let u : ℕ → ℂ := fun i => changeLevel (dvd_mul_left q p) χ i
    pref u (p*q) = 0 → firstMoment u (p*q) = 0 := by
  intro u
  let a : ℕ → ℂ := fun i => χ i
  have ha : ∀ i n, a (i+q*n) = a i := fun i n => by simp [a,Nat.cast_add,Nat.cast_mul]
  have hm := periodic_sums a ha p
  have ht : ∀ i, a (p*i) = a i := fun i => by simp [a,Nat.cast_mul,hv]
  have h0 : pref u (p*q) = ((p:ℂ)-1)*pref a q := by
    unfold pref u
    simp_rw [lift_split χ hp]
    change (∑ i ∈ Ico 1 (p*q+1), if p ∣ i then 0 else a i) = _
    rw [sum_delete_prime a hp.pos q]
    simp only [ht]
    rw [show (∑ i ∈ Ico 1 (p*q+1), a i) = _ from hm.1,pref]
    ring
  intro hu
  have hne : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have hz : pref a q = 0 := (mul_eq_zero.mp (h0.symm.trans hu)).resolve_left hne
  let f := fun i : ℕ => (i:ℂ)*a i
  have he : firstMoment u (p*q) = ∑ i ∈ Ico 1 (p*q+1), if p ∣ i then 0 else f i := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h : p ∣ i <;> simp [u,lift_split χ hp,h,f,a]
  have hf (i : ℕ) : f (p*i) = p * f i := by rw [show f (p*i) = (↑(p*i):ℂ)*a (p*i) from rfl,ht,Nat.cast_mul,mul_assoc]
  rw [he,sum_delete_prime f hp.pos]
  simp only [hf,← mul_sum]
  exact sub_eq_zero.mpr (hm.2 hz)

end

end Steps.Inverse
