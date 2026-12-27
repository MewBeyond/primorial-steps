import Steps.Basic

/-! Recover a shared homogeneous prefix by reducing one exact integer congruence. -/

-- Only definitional reduction is needed, including for the finite tests.
noncomputable section

namespace Steps.Pack

open Nat

noncomputable def value (x y : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c * x ^ cs.length + y * value x y cs

noncomputable def shift (j carry : ℕ) : List ℕ → List ℕ
  | [] => [carry]
  | c :: cs => (carry + c) :: shift j (j * c) cs

lemma shift_length (j carry : ℕ) (cs : List ℕ) :
    (shift j carry cs).length = cs.length + 1 := by
  induction cs generalizing carry with
  | nil => rfl
  | cons c cs ih => simp [shift, ih]

lemma shift_value (x y j carry : ℕ) (cs : List ℕ) :
    value x y (shift j carry cs) =
      carry * x ^ cs.length + (x + j * y) * value x y cs := by
  induction cs generalizing carry with
  | nil => simp [value, shift]
  | cons c cs ih =>
    rw [shift, value, shift_length, ih, value, List.length_cons, pow_succ]
    ring

noncomputable def expand : List ℕ → List ℕ
  | [] => [1]
  | j :: js => shift j 0 (expand js)

def form (js : List ℕ) (x y : ℕ) : ℕ := (js.map (fun j => x + j * y)).prod

lemma expand_length (js : List ℕ) : (expand js).length = js.length + 1 := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [expand, shift_length, ih, List.length_cons]

lemma expand_value (js : List ℕ) (x y : ℕ) : value x y (expand js) = form js x y := by
  induction js with
  | nil => simp [expand, value, form]
  | cons j js ih => simp [expand, shift_value, ih, form]

lemma value_le {cs : List ℕ} {x y z d : ℕ} (hx : x ≤ z) (hy : y ≤ z)
    (hlen : cs.length = d + 1) : value x y cs ≤ value 1 1 cs * z ^ d := by
  induction cs generalizing d with
  | nil => simp at hlen
  | cons c cs ih =>
    rw [value, value, one_pow, mul_one, one_mul, add_mul]
    have hd := Nat.succ.inj hlen
    apply Nat.add_le_add
    · rw [hd]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx d)
    cases d with
    | zero =>
      have he := List.eq_nil_of_length_eq_zero hd
      simp [he, value]
    | succ d =>
      refine (Nat.mul_le_mul hy (ih hd)).trans ?_
      rw [pow_succ', mul_left_comm]

/-- If the coefficient sums are below B, equality modulo B^k of the encodings
forces the first k coefficients to agree. Only two nonnegative tails remain. -/
theorem tails {B z x y k d : ℕ} {cs ds : List ℕ}
    (hb : 0 < B) (hx : x ≤ z) (hy : y ≤ z)
    (hc : cs.length = d + 1) (hd : ds.length = d + 1)
    (hcu : value 1 1 cs < B) (hdu : value 1 1 ds < B) (hk : k ≤ d)
    (he : value 1 B cs ≡ value 1 B ds [MOD B ^ k]) :
    ∃ U V : ℕ, U ≤ B * z ^ (d - k) ∧ V ≤ B * z ^ (d - k) ∧
      value x y cs + y ^ k * V = value x y ds + y ^ k * U := by
  induction k generalizing cs ds d with
  | zero =>
    refine ⟨value x y cs, value x y ds, ?_, ?_, ?_⟩
    · exact (value_le hx hy hc).trans (Nat.mul_le_mul_right _ hcu.le)
    · exact (value_le hx hy hd).trans (Nat.mul_le_mul_right _ hdu.le)
    · simp [add_comm]
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain _ | ⟨c, cs⟩ := cs
      · simp at hc
      obtain _ | ⟨e, ds⟩ := ds
      · simp at hd
      simp only [value, one_pow, mul_one, one_mul] at hcu hdu he
      have hl := Nat.ModEq.of_dvd (dvd_pow_self B (by omega : k + 1 ≠ 0)) he
      have hce : c = e := by
        change (c + B * _) % B = (e + B * _) % B at hl
        rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega : c < B), Nat.mod_eq_of_lt (by omega : e < B)] at hl
      subst e
      rw [pow_succ'] at he
      have hr := Nat.ModEq.mul_left_cancel' hb.ne' ((Nat.ModEq.refl c).add_left_cancel he)
      have hlc := Nat.succ.inj hc
      have hld := Nat.succ.inj hd
      obtain ⟨U, V, hu, hv, h⟩ :=
        ih hlc hld (by omega) (by omega) (by omega) hr
      rw [Nat.succ_sub_succ_eq_sub]
      refine ⟨U, V, hu, hv, ?_⟩
      rw [value, value, hlc, hld, pow_succ' y k, add_assoc, add_assoc,
        mul_assoc, mul_assoc, ← mul_add, ← mul_add, h]

theorem split_tail {xs ys : List ℕ} {B z x y d k : ℕ} (hb : 0 < B)
    (hx : x ≤ z) (hy : y ≤ z) (hl : xs.length = d) (hr : ys.length = d)
    (hxs : form xs 1 1 < B) (hys : form ys 1 1 < B) (hk : k ≤ d)
    (he : form xs 1 B ≡ form ys 1 B [MOD B ^ k]) :
    ∃ U V : ℕ, U ≤ B * z ^ (d - k) ∧ V ≤ B * z ^ (d - k) ∧
      form xs x y + y ^ k * V = form ys x y + y ^ k * U := by
  have hl' := (expand_length xs).trans (congrArg Nat.succ hl)
  have hr' := (expand_length ys).trans (congrArg Nat.succ hr)
  rw [← expand_value] at hxs hys
  rw [← expand_value, ← expand_value] at he ⊢
  exact tails hb hx hy hl' hr' hxs hys hk he

end Steps.Pack
