import Steps.SpacingBase

/-! A lower bound with the reduced step retained. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma first_raise {m k a b t C : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (h : Marks m t C) :
    (top m a b ^ powerIndex m k)^t ≤ (C * top m a b)^k *
      (b^k * weight k m a b ^ (k-1))^t := by
  let H := top m a b
  let W := weight k m a b
  have hp : 0 < H := by unfold H top;omega
  have hu := Nat.pow_le_pow_left (h a b ha hb hc) k
  have hh := single_charge (k := k) (m := m) (b := b) (by omega : 1 ≤ k) ha
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (H^m)^t by positivity)
  calc
    _ = (H ^ ((m-1)*t))^k := by
      change (H ^ powerIndex m k)^t * (H^m)^t = _
      rw [← mul_pow,← pow_add,index_sum hm hk,← pow_mul,← pow_mul]
      ring
    _ ≤ _ := hu
    _ = (C*H)^k * (b^k * rad (form m a b)^k)^t := by
      rw [mul_pow,pow_right_comm (b * rad _) t k,mul_pow b]
    _ ≤ (C*H)^k * (b^k * (H^m * W^(k-1)))^t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) _)
    _ = _ := by
      change _ = (C*H)^k * (b^k * W^(k-1))^t * (H^m)^t
      simp only [mul_pow]
      ring

lemma combine_scale {m k g b W H C t : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (h : (H ^ powerIndex m k)^t ≤ (C * H)^k * (b^k * W^(k-1))^t)
    (hw : W^k ≤ g) :
    (g*H)^(num m k*t) * b^((den m k-k^2)*t) ≤
      (C*H)^(k^2) * (g*b)^(den m k*t) := by
  let α := num m k
  let δ := den m k-k^2
  have h₁ : (H^α)^t ≤ (C*H)^(k^2) * (b^(k^2) * g^(k-1))^t := by
    have ha : H^α = (H ^ powerIndex m k)^k := by
      rw [← pow_mul,mul_comm];rfl
    rw [ha,pow_right_comm (H ^ powerIndex m k) k t]
    have hu := Nat.pow_le_pow_left h k
    rw [mul_pow ((C*H)^k),← pow_mul (C*H) k k,← sq k,pow_right_comm (b^k * _) t k,
      mul_pow (b^k),← pow_mul b k k,← sq k,pow_right_comm W (k-1) k] at hu
    exact hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)) _))
  have hb : k^2 + δ = den m k := Nat.add_sub_of_le (den_lower hm hk)
  have hg : α + (k-1) = den m k := rfl
  rw [mul_pow,pow_mul g,pow_mul H,pow_mul b,pow_mul (g*b)]
  calc
    _ ≤ (g^α)^t * ((C*H)^(k^2) * (b^(k^2) * g^(k-1))^t) * (b^δ)^t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)
    _ = (C*H)^(k^2) * ((g^α*g^(k-1))*(b^(k^2)*b^δ))^t := by
      simp only [mul_pow]
      ring
    _ = _ := by rw [← pow_add,← pow_add,hb,hg,mul_pow g b]

theorem height_inequality {m k a b g t C : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hg : 0 < g)
    (h : Marks m t C) (hr : Progression k m (g*a) (g*b)) :
    (g * top m a b)^(num m k*t) * b^((den m k-k^2)*t) ≤
      C^(k^2) * (g * top m a b)^(k^2) * (g*b)^(den m k*t) := by
  have hw := ((shape_iff (by omega) ha hc hg).mp hr).2
  have he := combine_scale hm hk (first_raise hm hk ha hb hc h) (Nat.le_of_dvd hg hw)
  apply le_trans he
  rw [mul_pow C]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_left _ hg) _))

end Steps.Spacing
