import Steps.QuinticDigit

/-! Simultaneously control the size and the divisibility of the leftover. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def Orbit (M x y : ℕ) : Prop :=
  x^2 = 1+77*y^2 ∧ 0 < y ∧ x+9*y ≤ 1000^M ∧
    x ≡ 2 [MOD 23] ∧ y ≡ 20 [MOD 23] ∧ 1+330*y^2 ≡ 30*x*y [MOD M]

lemma band77 {x y : ℕ} (h : x^2 = 1+77*y^2) (hy : 0 < y) :
    8*y ≤ x ∧ x ≤ 9*y := by constructor <;> nlinarith

lemma orbit_step {M x y a b : ℕ} (hg : 23 ∣ M)
    (h : Orbit M x y) (hu : Step23 M a b) :
    ∃ X Y : ℕ, Orbit (23*M) X Y := by
  obtain ⟨hn,hy,hs,hx',hy',he⟩ := h
  obtain ⟨_,h9⟩ := band77 hn hy
  have hl : 30*x*y ≤ 1+330*y^2 := by nlinarith [Nat.mul_le_mul_right y h9]
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hl).mp he.symm
  obtain ⟨j,hj,hc⟩ := root_digit M q
  obtain ⟨hf,hd⟩ := step23_mod hg hu j
  let c := (unitPower 77 a b j).1
  let d := (unitPower 77 a b j).2
  have h1 : c ≡ 1 [MOD 23] := hf.of_mul_right M
  have h0 : d ≡ 0 [MOD 23] := (hd.of_mul_right M).trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hg _) _))
  have h2 : 1+330*y^2 = 30*x*y+M*q := by omega
  have hc' : 0 < c := (unitPower_size (D := 77) (v := b)
    (by nlinarith [hu.1] : 0 < a) j).1
  refine ⟨x*c+77*y*d,y*c+x*d,norm_mul hn (unitPower_norm hu.1 j),by positivity,?_,?_,?_,
    new_digit hx' hy' hg h2 hc hf hd⟩
  · have hu' : c+9*d ≤ 1000^(M*j) := by
      rw [pow_mul]
      exact (unitPower_height (u := a) (v := b) (by decide : 77 ≤ 9^2) j).trans
        (Nat.pow_le_pow_left hu.2.2.1 _)
    calc
      _ ≤ (x+9*y)*(c+9*d) := by nlinarith
      _ ≤ 1000^M * 1000^(M*j) := Nat.mul_le_mul hs hu'
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.mul_le_mul_left M hj])
  · simpa only [mul_one,mul_zero,add_zero] using (hx'.mul h1).add (h0.mul_left (77*y))
  simpa only [mul_one,mul_zero,add_zero] using (hy'.mul h1).add (h0.mul_left x)

theorem lift23 (n : ℕ) : ∃ x y : ℕ, Orbit (23^(n+1)) x y := by
  induction n with
  | zero =>
    refine ⟨246401,28080,?_⟩
    unfold Orbit
    decide +kernel
  | succ n ih =>
    obtain ⟨x,y,h⟩ := ih
    obtain ⟨a,b,hh⟩ := steps23 n
    rw [pow_succ']
    exact orbit_step (dvd_pow_self _ (by omega)) h hh

end Steps.Spacing
