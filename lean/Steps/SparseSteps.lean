import Steps.IndependentPeriods
import Steps.CharacterTest

/-! A single sign at each chosen modulus suffices. The exponents of the
    sampled prime or composite powers may have arbitrarily large gaps. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope Steps.Slope.Race

open DirichletCharacter

def Tests (κ : ℕ → ℕ → ℕ) (q : ℕ) :=
  ∀ N : ℕ, ∃ e ≥ N, Moment (loss κ (q^(e+1)))

def Sparse (κ : ℕ → ℕ → ℕ) :=
  ∀ q : ℕ, 0 < q → ∃ d : ℕ, 2 ≤ d ∧ q ∣ d ∧ Tests κ d

lemma prime_support {q : ℕ} (χ : DirichletCharacter ℂ q) (e : ℕ) (s : ℂ) :
    truncation χ (q^(e+1)) s = total (fun i => χ i) s (q^(e+1)) := by
  apply sum_subset
  · intro i hi
    obtain ⟨hx,hy,_⟩ := mem_units.mp hi
    exact mem_Ico.mpr ⟨hx,Nat.lt_succ_iff.mpr hy⟩
  · intro i hi he
    obtain ⟨hx,hy⟩ := mem_Ico.mp hi
    have hn : ¬ i.Coprime q := fun hc => he (mem_units.mpr ⟨hx,
      Nat.lt_succ_iff.mp hy,(Nat.coprime_pow_right_iff (Nat.succ_pos e) i q).mpr hc⟩)
    rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime i q).mp hn),zero_mul]

theorem eventual_detection {q : ℕ} (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1) :
    ∀ᶠ e : ℕ in atTop, truncation χ (q^(e+1)) s ≠ 0 := by
  have hs := periods_nonzero (show 0 < q by omega) (fun i => χ i) (by simp)
    (fun i n => by simp [Nat.cast_add,Nat.cast_mul]) hl hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  filter_upwards [eventually_ge_atTop N] with e he
  rw [prime_support,pow_succ']
  exact hN _ (he.trans ((Nat.lt_two_pow_self (n:=e)).le.trans (Nat.pow_le_pow_left hq e)))

theorem sparse_level {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ)
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) (ht : Tests κ q) :
    RightFree q := by
  intro χ z hl hu he
  change 1/2 < z.re at hl
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventual_detection hq χ (s:=z) (by linarith) hu)
  obtain ⟨e,hne,hm⟩ := ht N
  have hb : 0 < q^(e+1) := pow_pos (by omega) _
  have hd : q ∣ q^(e+1) := dvd_pow_self q (Nat.succ_ne_zero e)
  haveI : NeZero (q^(e+1)) := ⟨hb.ne'⟩
  obtain ⟨μ,hμ⟩ := projected_moment hk hb hd χ hm
  have hx : z ≠ 1 := fun h0 => by simp [h0] at hu
  apply detects_zero χ (changeLevel hd χ) μ hμ hl hu (hN e hne)
  rw [LFunction_changeLevel hd χ (Or.inr hx),he,zero_mul]

def DirichletStrip := ∀ q : ℕ, ∀ [NeZero q], RightFree q

theorem sparse_converse {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) (h : Sparse κ) :
    DirichletStrip := by
  intro q inst χ z hl hu he
  obtain ⟨d,h2,hd,ht⟩ := h q (NeZero.pos q)
  haveI : NeZero d := ⟨by omega⟩
  have hx : z ≠ 1 := fun h0 => by simp [h0] at hu
  apply sparse_level hk h2 ht (changeLevel hd χ) z hl hu
  rw [LFunction_changeLevel hd χ (Or.inr hx),he,zero_mul]

end

end Steps.Inverse
