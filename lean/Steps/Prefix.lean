import Steps.ABC

/-! A shared prefix at every input, recovered from one large-base congruence. -/

namespace Steps.Pack

open Nat Finset
open scoped Classical

def Joint (n : ℕ) (p q : List ℕ) : Prop :=
  ∃ cs ds : List ℕ, ∀ x y : ℕ,
    form p x y + y^n*value x y ds = form q x y + y^n*value x y cs

lemma whole_tails {B n : ℕ} {p q : List ℕ}
    (hb : 0 < B) (hp : p.length = q.length)
    (hu : value 1 1 p < B) (hv : value 1 1 q < B) (hn : n < p.length)
    (he : value 1 B p ≡ value 1 B q [MOD B^n]) :
    ∃ cs ds : List ℕ, ∀ x y : ℕ,
      value x y p + y^n*value x y ds = value x y q + y^n*value x y cs := by
  induction n generalizing p q with
  | zero => exact ⟨p,q,by simp [add_comm]⟩
  | succ n ih =>
    obtain _ | ⟨c,p⟩ := p
    · simp at hn
    obtain _ | ⟨e,q⟩ := q
    · simp at hp
    simp only [value,one_pow,mul_one,one_mul] at hu hv he
    have hl := Nat.ModEq.of_dvd (dvd_pow_self B (by omega : n+1 ≠ 0)) he
    have hce : c = e := by
      change (c + B * _) % B = (e + B * _) % B at hl
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : c < B),
        Nat.mod_eq_of_lt (by omega : e < B)] at hl
    subst e
    rw [pow_succ'] at he
    have hr := Nat.ModEq.mul_left_cancel' hb.ne' ((Nat.ModEq.refl c).add_left_cancel he)
    have hlen := Nat.succ.inj hp
    obtain ⟨cs,ds,h⟩ := ih hlen (by omega) (by omega) (Nat.lt_of_succ_lt_succ hn) hr
    refine ⟨cs,ds,fun x y => ?_⟩
    rw [value,value,hlen,pow_succ' y n,add_assoc,add_assoc,
      mul_assoc,mul_assoc,← mul_add,← mul_add,h]

lemma joint_of_test {B n : ℕ} {p q : List ℕ} (hb : 0 < B)
    (hp : p.length = q.length) (hu : form p 1 1 < B) (hv : form q 1 1 < B)
    (hn : n ≤ p.length) (he : form p 1 B ≡ form q 1 B [MOD B^n]) : Joint n p q := by
  rw [← expand_value] at hu hv
  rw [← expand_value,← expand_value] at he
  obtain ⟨cs,ds,h⟩ := whole_tails hb (by rw [expand_length,expand_length,hp])
    hu hv (by rw [expand_length];omega) he
  exact ⟨cs,ds,fun x y => by rw [← expand_value,← expand_value,h]⟩

lemma value_step (p : List ℕ) (x y : ℕ) :
    value x y p ≡ value (x+y) y p [MOD y] := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    have ht : x ≡ x+y [MOD y] := by simp [Nat.ModEq]
    rw [value,value]
    exact ((ht.pow _).mul_left c).add (ih.mul_left y)

lemma form_step (p : List ℕ) (x y : ℕ) :
    form p x y ≡ form p (x+y) y [MOD y] := by
  rw [← expand_value,← expand_value]
  exact value_step _ _ _

end Steps.Pack
