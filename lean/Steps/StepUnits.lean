import Steps.UnitLift

/-! A small split prime and a sequence of units with prescribed tangent. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def Step23 (M a b : ℕ) : Prop :=
  a^2 = 1+77*b^2 ∧ 0 < b ∧ a+9*b ≤ 1000^M ∧
    a ≡ 1 [MOD 23*M] ∧ b ≡ 19*M [MOD 23*M]

lemma step_base : ∃ a b : ℕ, Step23 23 a b := by
  refine ⟨208145527340317318906851948782317566121367640005875853137014401,
          23720384283197892931584507500544456278827475168880237127988880,?_⟩
  unfold Step23
  decide +kernel

lemma step23_mod {M a b : ℕ} (hg : 23 ∣ M) (h : Step23 M a b) (j : ℕ) :
    (unitPower 77 a b j).1 ≡ 1 [MOD 23*M] ∧
    (unitPower 77 a b j).2 ≡ j*(19*M) [MOD 23*M] := by
  obtain ⟨_,_,_,ha,hb⟩ := h
  have hd : M ∣ b := (hb.dvd_iff (dvd_mul_left _ _)).mpr (dvd_mul_left _ _)
  obtain ⟨hx,hy⟩ := unit_tangent (D := 77) hg ha hd j
  exact ⟨hx,(hy.of_mul_left 23).trans (hb.mul_left _)⟩

lemma step_rise {M a b n : ℕ} (hM : M = 23^(n+1)) (h : Step23 M a b) :
    Step23 (23*M) (unitPower 77 a b 23).1 (unitPower 77 a b 23).2 := by
  obtain ⟨hn,hu,hh,ha,hb⟩ := h
  have hg : 23 ∣ M := hM ▸ dvd_pow_self 23 (by omega : n+1 ≠ 0)
  have hd : M ∣ b := (hb.dvd_iff (dvd_mul_left _ _)).mpr (dvd_mul_left _ _)
  obtain ⟨hx,hy⟩ := unit_tangent (D := 77) hg ha hd 23
  have hq : (unitPower 77 a b 23).2 ≡ 19*(23*M) [MOD 23*(23*M)] := by
    rw [mul_left_comm 19 23 M]
    exact hy.trans (hb.mul_left' _)
  have he := unitPower_norm hn 23
  have ht := unitPower_size (D := 77) (v := b) (by nlinarith : 0 < a) 23
  refine ⟨he,by omega,?_,?_,hq⟩
  · rw [mul_comm 23 M,pow_mul]
    exact (unitPower_height (u := a) (v := b) (by decide : 77 ≤ 9^2) 23).trans (Nat.pow_le_pow_left hh _)
  exact norm_first_digit hM (by decide) he (hx.of_mul_right M)
    ((hq.dvd_iff (dvd_mul_left _ _)).mpr (dvd_mul_left _ _))

theorem steps23 (n : ℕ) : ∃ a b : ℕ, Step23 (23^(n+1)) a b := by
  induction n with
  | zero => exact step_base
  | succ n ih =>
    obtain ⟨a,b,h⟩ := ih
    rw [pow_succ']
    exact ⟨_,_,step_rise rfl h⟩

end Steps.Spacing
