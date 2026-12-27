import Steps.QuinticForm

/-! Consecutive fifth-power divisors with a logarithmic gain. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma quintic_ineq {a b y : ℕ} (ha : a ≤ 97*y^2) (hb : b ≤ 91*y^2) (t : ℕ) :
    t^4*(a^5*b) ≤ 8827*(y*(a*t))^4 := by
  calc
    _ = (a*t)^4*(a*b) := by ring
    _ ≤ (a*t)^4*((97*y^2)*(91*y^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
    _ = _ := by ring

lemma quintic_height {x y a b M : ℕ} (h : Orbit M x y) (ha : a ≤ 97*y^2)
    (hb : b ≤ 91*y^2) : a^5*b ≤ 1000^(12*M) := by
  have hh : 97*y^2 ≤ (x+9*y)^2 := by
    obtain ⟨h8,_⟩ := band77 h.1 h.2.1
    nlinarith [Nat.mul_le_mul_right y h8]
  calc
    _ ≤ ((x+9*y)^2)^5*(x+9*y)^2 := Nat.mul_le_mul
      (Nat.pow_le_pow_left (ha.trans hh) _) (hb.trans ((by nlinarith : 91*y^2 ≤ 97*y^2).trans hh))
    _ = (x+9*y)^12 := by ring
    _ ≤ (1000^M)^12 := Nat.pow_le_pow_left h.2.2.1 _
    _ = _ := by rw [← pow_mul,mul_comm M 12]

theorem quintic_growth {n : ℕ} (hn : 0 < n) :
    ∃ x a b : ℕ, 23^n ≤ x ∧ x+1 ≤ 1000^(12*(23^n)^5) ∧
      a^5 ∣ x ∧ b^5 ∣ x+1 ∧ (23^n)^4*x ≤ 8827*(a*b)^4 := by
  let t := 23^n
  obtain ⟨X,y,h⟩ := lift23 (n*5-1)
  rw [show n*5-1+1 = n*5 by omega,pow_mul] at h
  obtain ⟨a,b,ha,hu,hb,hv,hd,hq⟩ := quintic_data h
  let x := a^5*b-1
  have hy : 0 < y := h.2.1
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hp : 0 < a^5*b := by positivity
  have he : x+1 = a^5*b := by unfold x;omega
  have ht : 2 ≤ t := (show 2 ≤ (23:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) hn)
  have hg : t^2 ≤ x+1 :=
    (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 2 ≤ 5)).trans
      ((Nat.le_of_dvd (by omega) hd).trans ((Nat.le_mul_of_pos_left b
        (by positivity : 0 < a^5)).trans he.ge))
  refine ⟨x,y,a*t,show t ≤ x by nlinarith,?_,?_,?_,?_⟩
  · rw [he]
    exact quintic_height h hu hv
  · exact (Nat.modEq_iff_dvd' hp).mp hq
  · rw [he,mul_pow]
    exact Nat.mul_dvd_mul (dvd_refl _) hd
  exact (Nat.mul_le_mul_left _ (show x ≤ a^5*b by omega)).trans (quintic_ineq hu hv t)

theorem quintic_pair : LargePair 5 := by
  intro B _
  let n := 8827*B+1
  obtain ⟨x,a,b,hx,_,ha,hb,hg⟩ := quintic_growth (show 0 < n by unfold n;omega)
  have ht : n ≤ 23^n := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  refine ⟨x,a,b,(show B ≤ n by unfold n;omega).trans (ht.trans hx),ha,hb,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8827)
  rw [← mul_assoc]
  have hl : 8827*B ≤ (23^n)^4 := (show 8827*B ≤ n by unfold n;omega).trans
    (ht.trans ((pow_one _).ge.trans (Nat.pow_le_pow_right (by positivity) (by decide))))
  exact (Nat.mul_le_mul_right _ hl).trans hg

end Steps.Spacing
