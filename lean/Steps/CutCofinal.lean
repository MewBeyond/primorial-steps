import Steps.CutTransfer
import Steps.Reflected

/-! A converse over varying sets of prime divisors. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open DirichletCharacter

def Cover (κ : ℕ → ℕ → ℕ) :=
  ∀ q : ℕ, 0 < q → ∀ B : ℝ, 1 ≤ B →
    ∃ b : ℕ, 0 < b ∧ q ∣ b ∧ Enough b B ∧ Moment (loss κ b)

theorem varied {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hl : 0 < s.re) (hu : s.re < 1) :
    ∃ Q : ℕ, 0 < Q ∧ q ∣ Q ∧ ∃ B : ℝ, 1 ≤ B ∧
      ∀ b : ℕ, 0 < b → Q ∣ b → Enough b B → truncation χ b s ≠ 0 := by
  obtain ⟨L,hL⟩ := large_enough hl hu
  obtain ⟨Q,hQ,hq,hp,ξ,hξ,hv⟩ := prepare_level χ L
  haveI : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨B,hB,hb⟩ := varying_nonzero hl hu hL hp hξ
  refine ⟨Q,hQ,hq,B,hB,fun b h0 hd he => ?_⟩
  have hh : truncation χ b s = truncation ξ b s := by
    refine sum_congr rfl fun i hi => ?_
    rw [hv i ((Steps.Slope.mem_units.mp hi).2.2.of_dvd_right hd)]
  rw [hh]
  exact hb b h0 hd he

lemma no_escape {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) (h : Cover κ) :
    DirichletStrip := by
  intro q hq χ s hl hu hz
  change 1/2 < s.re at hl
  have hl0 : 0 < s.re := by linarith
  have hs : s ≠ 1 := fun he => by simp [he] at hu
  obtain ⟨Q,hQ,hq',B,hB,hb⟩ := varied χ hl0 hu
  obtain ⟨b,h0,hd,he,hm⟩ := h Q hQ B hB
  haveI : NeZero b := ⟨h0.ne'⟩
  have hd' := hq'.trans hd
  obtain ⟨μ,hμ⟩ := projected_moment hk h0 hd' χ hm
  apply detects_zero χ (changeLevel hd' χ) μ hμ hl hu (hb b h0 hd he)
  rw [LFunction_changeLevel hd' χ (Or.inr hs),hz,zero_mul]

def CofinalTests (κ : ℕ → ℕ → ℕ) (bs : ℕ → ℕ) :=
  ∀ N : ℕ, ∃ n ≥ N, Moment (loss κ (bs n))

def Adequate (bs : ℕ → ℕ) :=
  ∀ q : ℕ, 0 < q → ∀ B : ℝ, 1 ≤ B →
    ∀ᶠ n in atTop, 0 < bs n ∧ q ∣ bs n ∧ Enough (bs n) B

lemma reaches_cover {κ : ℕ → ℕ → ℕ} {bs : ℕ → ℕ}
    (ha : Adequate bs) (h : CofinalTests κ bs) : Cover κ := by
  intro q hq B hB
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha q hq B hB)
  obtain ⟨n,hn,ht⟩ := h N
  obtain ⟨h₁,h₂,h₃⟩ := hN n hn
  exact ⟨bs n,h₁,h₂,h₃,ht⟩

theorem chain_test {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) {bs : ℕ → ℕ}
    (ha : Adequate bs) :
    CofinalTests κ bs ↔ PrimitiveGRH := by
  refine ⟨fun h => strip_primitive (no_escape hk (reaches_cover ha h)),fun h N => ?_⟩
  obtain ⟨n,hn,hh,_,_⟩ := ((eventually_ge_atTop N).and (ha 1 (by decide) 1 le_rfl)).exists
  exact ⟨n,hn,forward_low hk hh (prime_estimates (primitive_strip h) _ hh)⟩

end

end Steps.Inverse
