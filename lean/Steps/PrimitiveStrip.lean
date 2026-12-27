import Steps.Forward

/-! The exact primitive-character zero-location statement, with the integers
    giving gamma-factor zeros removed. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open DirichletCharacter Complex

def trivialSet {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2*(n+1) | n : ℕ} else
  if χ.Odd then {-2*n - 1 | n : ℕ} else {-2*n | n : ℕ}

def PrimitiveGRH :=
  ∀ q : ℕ, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ s : ℂ, LFunction χ s = 0 → s ∉ Int.cast '' trivialSet χ → s.re = 1/2

variable {q : ℕ}

lemma trivial_nonpositive (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s ∈ Int.cast '' trivialSet χ) : s.re ≤ 0 := by
  obtain ⟨z,hz,rfl⟩ := hs
  have h : z ≤ 0 := by
    unfold trivialSet at hz
    split at hz
    · obtain ⟨n,rfl⟩ := hz; omega
    split at hz <;> obtain ⟨n,rfl⟩ := hz <;> omega
  rw [intCast_re]
  exact_mod_cast h

lemma extra_factors {b : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : ∏ p ∈ b.primeFactors, (1-χ p * (p:ℂ)^(-s)) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have hu : ‖χ p * (p:ℂ)^(-s)‖ < 1 := by
    rw [norm_mul,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast h.pos),neg_re]
    exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h.one_lt) (neg_neg_of_pos hs))
  apply sub_ne_zero.mpr
  intro he
  rw [← he,norm_one] at hu
  exact lt_irrefl _ hu

theorem primitive_strip (h : PrimitiveGRH) : DirichletStrip := by
  intro b hb χ s hl hu
  change 1/2 < s.re at hl
  have hs : s ≠ 1 := fun e => by simp [e] at hu
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero (NeZero.ne b)⟩
  let ψ := χ.primitiveCharacter
  have hp : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hd : χ.conductor ∣ b := χ.conductor_dvd_level
  have he : LFunction χ s = LFunction (changeLevel hd ψ) s :=
    congrArg (fun ξ : DirichletCharacter ℂ b => LFunction ξ s) χ.factorsThrough_conductor.eq_changeLevel
  rw [he,LFunction_changeLevel hd ψ (Or.inr hs)]
  refine mul_ne_zero ?_ (extra_factors ψ (by linarith))
  intro hz
  have hn : s ∉ Int.cast '' trivialSet ψ := fun t => by
    linarith [trivial_nonpositive ψ t]
  exact hl.ne' (h _ ψ hp s hz hn)

variable [NeZero q]

lemma root_unit_nonzero {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) :
    rootNumber χ ≠ 0 := by
  intro he
  have h := hp.completedLFunction_one_sub (-1)
  rw [he,mul_zero,zero_mul,show (1:ℂ)-(-1)=2 by ring] at h
  have hn := LFunction_ne_zero_of_one_le_re χ (s:=2) (Or.inr (by norm_num)) (by norm_num)
  rw [LFunction_eq_completed_div_gammaFactor χ 2 (Or.inl (by norm_num)),h,zero_div] at hn
  exact hn rfl

lemma primitive_principal {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (he : χ = 1) :
    q = 1 := by
  rw [IsPrimitive,he,conductor_one (NeZero.ne _)] at hp
  exact hp.symm

end

end Steps.Inverse
