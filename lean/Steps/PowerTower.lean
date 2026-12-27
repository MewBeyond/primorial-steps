import Steps.Forward

/-! Localized equivalence over every tower of powers of a fixed base. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open DirichletCharacter Steps.Slope Steps.Contour

lemma same_support {d e q : ℕ} (χ : DirichletCharacter ℂ (q^(d+1))) (s : ℂ) :
    truncation χ (q^(e+1)) s = total (fun i => χ i) s (q^(e+1)) := by
  apply sum_subset
  · intro i hi
    obtain ⟨hx,hy,_⟩ := mem_units.mp hi
    exact mem_Ico.mpr ⟨hx,Nat.lt_succ_iff.mpr hy⟩
  · intro i hi he
    obtain ⟨hx,hy⟩ := mem_Ico.mp hi
    have hn : ¬ i.Coprime (q^(d+1)) := fun hc => he (mem_units.mpr ⟨hx,
      Nat.lt_succ_iff.mp hy,(Nat.coprime_pow_right_iff (Nat.succ_pos e) i q).mpr
        ((Nat.coprime_pow_right_iff (Nat.succ_pos d) i q).mp hc)⟩)
    rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hn),zero_mul]

lemma tower_right {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ) {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (h : Tests κ q) (d : ℕ) : RightFree (q^(d+1)) := by
  intro χ z hl hu he
  change 1/2 < z.re at hl
  obtain ⟨N,hN⟩ := eventually_atTop.1 (periods_nonzero (NeZero.pos (q^(d+1))) (fun i => χ i)
    (by simp) (fun i n => by simp [Nat.cast_add,Nat.cast_mul]) (by linarith : 0 < z.re) hu)
  obtain ⟨e,hne,hm⟩ := h (N+d)
  have hb : 0 < q^(e+1) := NeZero.pos _
  have hd : q^(d+1) ∣ q^(e+1) := pow_dvd_pow q (by omega)
  have hcut : truncation χ (q^(e+1)) z ≠ 0 := by
    rw [same_support,show e+1=d+1+(e-d) by omega,pow_add q (d+1) (e-d)]
    exact hN _ ((show N ≤ e-d by omega).trans
      ((Nat.lt_two_pow_self (n:=e-d)).le.trans (Nat.pow_le_pow_left hq _)))
  obtain ⟨μ,hμ⟩ := projected_moment hk hb hd χ hm
  have hx : z ≠ 1 := fun h0 => by simp [h0] at hu
  apply detects_zero χ (changeLevel hd χ) μ hμ hl hu hcut
  rw [LFunction_changeLevel hd χ (Or.inr hx),he,zero_mul]

theorem tower_equivalence {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ)
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Tests κ q ↔ ∀ d : ℕ, RightFree (q^(d+1)) := by
  refine ⟨fun h => tower_right hk hq h,fun h N => ⟨N,le_rfl,?_⟩⟩
  exact forward_low hk (NeZero.pos _) (right_prime_estimate (h N))

theorem tower_rigidity {κ τ : ℕ → ℕ → ℕ} (hk : OrderOK κ) (ht : OrderOK τ)
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) (h : Tests κ q) (d : ℕ) :
    Moment (difference τ (q^(d+1))) :=
  forward ht (NeZero.pos _) (right_prime_estimate (tower_right hk hq h d))

end

end Steps.Inverse
