import Steps.FullLimit

/-! The common endpoint of the two full-part questions in the matched orders. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma power_finish {x d A B p q C R : ℕ} (hx : 0 < x) (hh : d^A ≤ C*x^B)
    (h : B*q < p*A) (hR : R^A*C^q < x) : R*d^q < x^p := by
  by_contra! hu
  have ht := Nat.pow_le_pow_left hu A
  rw [mul_pow,pow_right_comm d q A,← pow_mul] at ht
  apply (Nat.mul_lt_mul_of_pos_right hR (show 0 < x^(B*q) by positivity)).not_ge
  calc
    _ = x^(B*q+1) := by rw [_root_.pow_succ']
    _ ≤ x^(p*A) := Nat.pow_le_pow_right hx h
    _ ≤ _ := ht
    _ ≤ R^A*(C*x^B)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
    _ = _ := by rw [mul_pow,← pow_mul,← mul_assoc]

def UpperParts (m k : ℕ) : Prop :=
  ∀ p q : ℕ, k*q < p*(k-1) → ∀ R : ℕ, ∃ L : ℕ, ∀ x ≥ L,
    parts m k x ≤ part k (form m x 1) ∧ R*part k (form m x 1)^q < x^p

theorem bound_parts {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (h : Pack.IntegerFamily) : UpperParts m k := by
  intro p q hp R
  let t := k*q+1
  obtain ⟨C,_,hc⟩ := h.profiles hm (show 1 ≤ t by unfold t;omega)
  let u := (k-1)*t
  let v := k+k*t
  let M := (C*m)^k*m^(k*t)
  have hh : v*q < p*u := by
    unfold u v
    have ha := Nat.mul_le_mul_right t hp
    have ht : k*q+1=t := rfl
    nlinarith only [ha,ht]
  refine ⟨R^u*M^q+1,fun x hx => ?_⟩
  have hx' : 0 < x := by omega
  have hF : 0 < form m x 1 := prod_pos (fun _ _ => by omega)
  obtain ⟨hd,hg⟩ := part_spec k hF
  have ht := full_limit hm hk hx' (by decide) (Nat.coprime_one_right x) hc hd hg
  have h₁ : rad 1 = 1 := by simp [rad]
  have h₂ : top m x 1 ≤ m*x := by
    rw [top,mul_one]
    have hh' := Nat.le_mul_of_pos_right (m-1) hx'
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ m),
      congrArg (fun z => z*x) (Nat.sub_add_cancel (by omega : 1 ≤ m))]
  rw [h₁,one_mul] at ht
  refine ⟨parts_le _ _ hx',power_finish (C := M) hx' ?_ hh hx⟩
  calc
    _ ≤ _ := ht
    _ ≤ (C*(m*x))^k*(m*x)^(k*t) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h₂) _) (Nat.pow_le_pow_left h₂ _)
    _ = _ := by
      unfold M v
      rw [← mul_assoc C m,mul_pow,mul_pow m,pow_add]
      ring

theorem matched_parts {m k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k) (hc : Matched k)
    (h : Pack.IntegerFamily) :
    UpperParts m k ∧ ∀ R : ℕ, 0 < R → ∃ x : ℕ, R ≤ x ∧
      R*x^k ≤ (parts m k x)^(k-1) ∧ parts m k x ≤ part k (form m x 1) :=
  ⟨bound_parts hm (by omega) h,unbounded_parts hm hk hc⟩

end Steps.Spacing
