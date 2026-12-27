import Steps.AllHeights

/-! Passage from a logarithmic budget to a finite set of possible steps. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

open Filter

noncomputable def ceilingRate (v : ℕ) := (v : ℝ)*Real.log 4

lemma log_bound {S m v : ℕ} (hs : 0 < S)
    (he : Real.log (S : ℝ) ≤ ceilingRate v * m) : S ≤ (4^v)^m := by
  have h : (S : ℝ) ≤ ((4^v)^m : ℕ) := by
    apply (Real.log_le_log_iff (by exact_mod_cast hs) (by positivity)).mp
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow,mul_comm (m : ℝ)]
    exact he
  exact_mod_cast h

lemma log_extra {m a b v B : ℕ} {ε : ℝ} (hε : 0 < ε) {D : ℕ}
    (hD : 2*Real.log 4 < ε*D) (hm : factor v*D^2 ≤ m)
    (hh : top m a b < factor v*(m-1)) (hp : 0 < B)
    (hB : B ≤ 4^(top m a b).sqrt) :
    2*Real.log (B : ℝ) ≤ ε*m := by
  let R := (top m a b).sqrt
  have hl := bound_root hh hm
  have hr : (R : ℝ)*D ≤ (m : ℝ) := by exact_mod_cast hl
  have hu := Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < B)
    (show (B : ℝ) ≤ ((4^R : ℕ) : ℝ) by exact_mod_cast hB)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hu
  linarith only [hu, mul_le_mul_of_nonneg_left hr hε.le,
    mul_le_mul_of_nonneg_left hD.le (Nat.cast_nonneg (α := ℝ) R)]

lemma finite_slope {m a b v M : ℕ} {t : ℝ} (hm : 2 ≤ m)
    (ha : 0 < a) (hc : a.Coprime b) (hM : 0 < M) (hd : ∀ i < m, a+i*b ∣ M)
    (hl : Real.log (M : ℝ) ≤ t*m)
    (h : ceilingRate v < (ceilingRate v - t)*m) : b < 4^v := by
  by_contra! hu
  have hh : (4^v)^(m-1) ≤ M :=
    chord_lower hm ha hc hM hd ((Nat.mul_le_mul_right _ hu).trans
      (by rw [mul_comm b]; exact Nat.le_add_left _ _))
  have he : Real.log ((((4^v)^(m-1) : ℕ)) : ℝ) ≤ Real.log M :=
    Real.log_le_log (by positivity) (by exact_mod_cast hh)
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow,
    Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at he
  unfold ceilingRate at h
  linarith only [h,hl,he]

theorem affordable {v : ℕ} {θ ε : ℝ} (hε : 0 < ε)
    (ht : θ+ε < ceilingRate v) :
    ∀ᶠ m : ℕ in atTop, ∀ a b S : ℕ, 0 < a → a.Coprime b → 0 < S →
      Real.log (S : ℝ) ≤ θ*m → Covers m a b S → top m a b ≤ m^2 →
      b < 4^v ∧ top m a b ≤ factor v*m ∧
      ∃ M : ℕ, 0 < M ∧ (∀ i < m, a+i*b ∣ M) ∧ Real.log (M : ℝ) ≤ (θ+ε)*m := by
  obtain ⟨D,hD⟩ := (eventually_scale hε (2*Real.log 4)).exists
  filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop (factor v*D^2),
    eventually_scale (sub_pos.mpr ht) (ceilingRate v)] with m hm hl h a b S ha hab hS hu hs hh
  have hw := log_bound hS (hu.trans (mul_le_mul_of_nonneg_right (by linarith : θ ≤ ceilingRate v)
    (Nat.cast_nonneg m)))
  obtain ⟨B,hB,hsize,hcover⟩ := small_carrier (top m a b).sqrt
  have hd := square_carrier hm ha hab hs hh hcover
  have hR : (top m a b).sqrt ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [sq (top m a b).sqrt]
    exact (Nat.sqrt_le _).trans hh
  have he := linear_cap hm ha hab hS hw hB hd
    (hsize.trans (Nat.pow_le_pow_right (by decide) hR))
  have hb := log_extra hε hD hl he hB hsize
  have hp : 0 < S*B^2 := by positivity
  have hlog : Real.log ((S*B^2 : ℕ) : ℝ) ≤ (θ+ε)*m := by
    rw [Nat.cast_mul,Nat.cast_pow, Real.log_mul (by positivity) (by positivity),Real.log_pow]
    push_cast
    linarith only [hb,hu]
  exact ⟨finite_slope (by omega) ha hab hp hd hlog h,
    he.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)), _,hp,hd,hlog⟩

end Steps.Slope
