import Steps.CubicTerms
import Steps.EvenBuild
import Steps.CubicPair
import Steps.QuinticPair

/-! Matching upper and lower exponents, including the cubic endpoint. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma extra_bound {s : ℕ} (hs : 4 ≤ s) : extra s ≤ 3*s^4 := by
  have ht : 9 ≤ s^2 := by nlinarith
  have hu := Nat.pow_le_pow_left ht 2
  unfold extra
  nlinarith only [hu,Nat.mul_le_mul_right (s^2) ht]

lemma save_cube {s w Q x n : ℕ} (hs : 4 ≤ s) (hh : s^3 = x+27)
    (hw : w = 2^n*Q) (he : w^2 ≤ 4*s) :
    (2^n)^2*(6*Q*extra s)^2 ≤ 10368*x^3 := by
  have h₁ := Nat.pow_le_pow_left hs 3
  have h₂ : s^3 ≤ 2*x := by omega
  calc
    _ = 36*w^2*(extra s)^2 := by rw [hw];ring
    _ ≤ 36*(4*s)*(3*s^4)^2 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ he) (Nat.pow_le_pow_left (extra_bound hs) _)
    _ = 1296*(s^3)^3 := by ring
    _ ≤ 1296*(2*x)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)
    _ = 10368*x^3 := by ring

theorem three_cubic_raw : ∀ B : ℕ, 0 < B → ∃ x T : ℕ, B ≤ x ∧ 0 < T ∧
    (∀ i < 3, Full 3 (T^3*(x+i*27))) ∧ B*T^2 ≤ x^3 ∧ 27 ∣ x := by
  intro B hB
  let n := 10368*B+32
  obtain ⟨w,y,Q,hp,hw,hl,hq,hy,hy3⟩ := pell_points n
  let s := y*(w+1)
  let x := s^3-27
  have he := pell_identity hp (rfl : s = _)
  obtain ⟨hs,hw'⟩ := pell_bounds hp (rfl : s = _) hy
  have hu : s ≤ s^3 := (pow_one s).ge.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hx : B ≤ x := by unfold x;unfold n at hl;omega
  have hh : s^3 = x+27 := by unfold x;omega
  have ht : 0 < 6*Q*extra s := by unfold extra;positivity
  have hd : 27 ∣ s^3 := pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left hy3 (w+1)) 3
  rw [hh] at hd
  refine ⟨x,6*Q*extra s,hx,ht,triple hq (by omega) hh hw he,?_,
    (Nat.dvd_add_left (dvd_refl _)).mp hd⟩
  change B * (6*Q*extra s)^2 ≤ x^3
  have hb : 10368*B ≤ (2^n)^2 :=
    (show 10368*B ≤ n by unfold n;omega).trans (Nat.lt_two_pow_self.le.trans
      ((pow_one (2^n)).ge.trans (Nat.pow_le_pow_right (by positivity) (by decide))))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 10368 by decide)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ hb).trans (save_cube (by omega) hh hw hw')

theorem three_cubic : Build 3 3 27 := by
  intro B hB
  obtain ⟨x,T,hx,hT,hf,he,_⟩ := three_cubic_raw B hB
  exact ⟨x,T,hx,hT,hf,he⟩

theorem consecutive_cubic : Build 3 3 1 := by
  intro B hB
  obtain ⟨x,T,hx,hT,hf,he,a,rfl⟩ := three_cubic_raw (27^3*3^2*B) (by positivity)
  refine ⟨a,3*T,by omega,by positivity,?_,?_⟩
  · intro i hi
    rw [show (3*T)^3*(a+i*1) = T^3*(27*a+i*27) by ring]
    exact hf i hi
  change B*(3*T)^2 ≤ a^3
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 27^3)
  rwa [show 27^3*(B*(3*T)^2) = 27^3*3^2*B*T^2 by ring,← mul_pow]

theorem fast_cubic {m : ℕ} (hm : 3 ≤ m) : Fast m 3 :=
  (consecutive_cubic.more (by decide) hm).fast (by decide) (by decide)

def Matched (k : ℕ) := k = 3 ∨ k = 5 ∨ Even k

theorem large_pair {k : ℕ} (hk : 3 ≤ k) (h : Matched k) : LargePair k := by
  rcases h with rfl | rfl | h
  · exact cubic_pair
  · exact quintic_pair
  exact even_pair (by obtain ⟨_,he⟩ := h;omega) h

theorem fast_matched {m k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k) (h : Matched k) :
    Fast m k :=
  (((large_pair hk h).toBuild (by omega)).more le_rfl hm).fast (by omega) (by decide)

/-- A two-sided integer characterization of the spacing exponent. -/
theorem sharp {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (hcase : Matched k) (h : AllLosses m) : Lower m k ∧ Fast m k :=
  ⟨spacing_lower hm hk h,fast_matched (by omega) hk hcase⟩

theorem thirtyfive_thirtyninths (h : AllLosses 3) :
    num 3 5 = 35 ∧ den 3 5 = 39 ∧ Lower 3 5 ∧ Fast 3 5 :=
  ⟨rfl,rfl,sharp le_rfl (by decide) (Or.inr (Or.inl rfl)) h⟩

theorem nine_elevenths (h : AllLosses 3) :
    num 3 3 = 9 ∧ den 3 3 = 11 ∧ Lower 3 3 ∧ Fast 3 3 :=
  ⟨rfl,rfl,sharp le_rfl le_rfl (Or.inl rfl) h⟩

end Steps.Spacing
