import Steps.EndpointCharge

/-! The main weighted inequality. The reduced height is paid for only in
    the error, and only the distinct primes of the reduced step remain. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma scale_charge {m k g a r W H C t : ℕ}
    (h : (H ^ (powerIndex m k+1))^t ≤ (C*H)^k * (r^k*a*W^(k-1))^t)
    (hw : W^k ≤ g) :
    (g*H)^((num m k+k)*t) ≤
      (C*H)^(k^2) * ((g*a)^k * g^(den m k) * r^(k^2))^t := by
  let u := num m k
  have h₁ : (H^(u+k))^t ≤ (C*H)^(k^2) * (r^(k^2) * a^k * g^(k-1))^t := by
    have ha : H^(u+k) = (H ^ (powerIndex m k+1))^k := by
      rw [← pow_mul,add_mul,one_mul,mul_comm (powerIndex m k)];rfl
    rw [ha,pow_right_comm (H ^ (powerIndex m k+1)) k t]
    have hu := Nat.pow_le_pow_left h k
    rw [mul_pow ((C*H)^k),← pow_mul (C*H) k k,← sq k,pow_right_comm (r^k*a*_) t k,
      mul_pow (r^k*a),mul_pow (r^k),← pow_mul r k k,← sq k,pow_right_comm W (k-1) k] at hu
    exact hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)) _))
  rw [mul_pow,pow_mul g,pow_mul H]
  refine (Nat.mul_le_mul_left _ h₁).trans_eq ?_
  unfold den
  simp only [pow_add,mul_pow]
  ring

theorem weighted_height {m k a b g t C : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hg : 0 < g)
    (h : Pack.RadicalMarks m t C) (hr : Progression k m (g*a) (g*b)) :
    (g*top m a b)^((num m k+k)*t) ≤
      (C*top m a b)^(k^2) * ((g*a)^k * g^(den m k) * (rad b)^(k^2))^t := by
  have hw := ((shape_iff hm ha hc hg).mp hr).2
  exact scale_charge (first_term_raise hm hk ha hb hc h) (Nat.le_of_dvd hg hw)

theorem three_scales {m k N d t C : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hn : 0 < N) (hd : 0 < d) (h : Pack.RadicalMarks m t C) (hr : Progression k m N d) :
    top m N d^((num m k+k)*t) ≤ (C*top m N d)^(k^2) *
      (N^k * (N.gcd d)^(den m k) * (rad (d/(N.gcd d)))^(k^2))^t := by
  let g := N.gcd d
  let a := N/g
  let b := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have he : g*a=N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
  have he' : g*b=d := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
  have ha := Nat.pos_of_mul_pos_left (show 0 < g*a by omega)
  have hb := Nat.pos_of_mul_pos_left (show 0 < g*b by omega)
  have hh := weighted_height hm hk ha hb (Nat.coprime_div_gcd_div_gcd hg) hg h (by rwa [he,he'])
  have hx : g*top m a b = top m N d := by rw [top,top,mul_add,he,mul_left_comm g _ b,he']
  have hl := (Nat.le_mul_of_pos_left (top m a b) hg).trans_eq hx
  rw [hx,he] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hl) _))

end Steps.Spacing
