import Steps.SpacingLower

/-! Eliminating the loss for each fixed exponent strictly below num/den. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma unscaled {m k N d t C : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (hn : 0 < N) (hd : 0 < d) (h : Marks m t C) (hr : Progression k m N d) :
    ∃ X : ℕ, N ≤ X ∧ X^(num m k*t) ≤ C^(k^2) * X^(k^2) * d^(den m k*t) := by
  let g := N.gcd d
  let a := N / g
  let b := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have he : g*a = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
  have he' : g*b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
  have ha := Nat.pos_of_mul_pos_left (show 0 < g*a by omega)
  have hb := Nat.pos_of_mul_pos_left (show 0 < g*b by omega)
  have hh := height_inequality hm hk ha hb (Nat.coprime_div_gcd_div_gcd hg) hg h
    (by rwa [he,he'])
  rw [he'] at hh
  exact ⟨g * top m a b, he.ge.trans (Nat.mul_le_mul_left _ (Nat.le_add_right a _)),
    (Nat.le_mul_of_pos_right _ (by positivity)).trans hh⟩

lemma eventual_size {X d a c e p q t R C : ℕ} (hx : 0 < X)
    (hh : X^(a*t) ≤ C^e * X^e * d^(c*t)) (hp : p*c < q*a)
    (ht : e*q < t) (hd : d^q ≤ R*X^p) :
    X ≤ C^(e*q) * R^(c*t) := by
  have hg : e*q+p*(c*t)+1 ≤ a*t*q := by
    have := Nat.mul_le_mul_right t hp
    nlinarith only [this,ht]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < X^(e*q+p*(c*t)) by positivity)
  calc
    _ = X^(e*q+p*(c*t)+1) := by rw [pow_succ']
    _ ≤ X^(a*t*q) := Nat.pow_le_pow_right hx hg
    _ = (X^(a*t))^q := pow_mul _ _ _
    _ ≤ (C^e * X^e * d^(c*t))^q := Nat.pow_le_pow_left hh _
    _ = C^(e*q) * X^(e*q) * (d^q)^(c*t) := by
      rw [mul_pow,mul_pow,← pow_mul C,← pow_mul X,pow_right_comm d]
    _ ≤ C^(e*q) * X^(e*q) * (R*X^p)^(c*t) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
    _ = _ := by rw [mul_pow R,← pow_mul X p,pow_add];ring

theorem spacing_lower {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (h : AllLosses m) : Lower m k := by
  intro p q hp R _
  let t := k^2*q+1
  obtain ⟨C,_,hC⟩ := h t (by unfold t;omega)
  refine ⟨C^(k^2*q)*R^(den m k*t)+1,?_⟩
  intro N d hN hd hr
  obtain ⟨X,hx,hh⟩ := unscaled hm hk (by omega : 0 < N) hd hC hr
  by_contra! hn
  have hu := eventual_size (by omega : 0 < X) hh hp (by unfold t;omega)
    (hn.trans (Nat.mul_le_mul_left R (Nat.pow_le_pow_left hx p)))
  omega

end Steps.Spacing
