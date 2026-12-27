import Steps.BinaryCover

/-! Arbitrary carries in the two low digits cost less than two blocks. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical

variable {q : ℕ} [NeZero q]

lemma digit_shift {L H y a : ℕ} (t : ZMod q) (hl : 0 < L) (hh : H ≤ q)
    (ht : H*((y/L:ℕ)+(↑(a/L:ℕ)+t*(a:ZMod q))).val < 4*q) :
    H*((y+(1+t.val*L)*a)%(q*L)) < 6*(q*L) := by
  let w : ZMod q := (y/L:ℕ)+(↑(a/L:ℕ)+t*(a:ZMod q))
  have hs : y/L+(a/L+t.val*a) ≡ w.val [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [w]
  have he : y+(1+t.val*L)*a =
      y%L+a%L+(y/L+(a/L+t.val*a))*L := by
    have hy := Nat.mod_add_div y L
    have ha := Nat.mod_add_div a L
    nlinarith only [hy,ha]
  have hv := (hs.mul_right' L).add_left (y%L+a%L)
  rw [he,show _ % (q*L) = _ % (q*L) from hv]
  have he' := Nat.mul_le_mul_left H (Nat.mod_le (y%L+a%L+w.val*L) (q*L))
  have hb := Nat.mul_le_mul hh (show y%L+a%L ≤ 2*L by
    have h₁ := Nat.mod_lt y hl
    have h₂ := Nat.mod_lt a hl
    omega)
  change H*w.val < _ at ht
  exact he'.trans_lt (by nlinarith only [hb,Nat.mul_lt_mul_of_pos_right ht hl])

theorem grid_shift {s : Finset ℕ} {A : Finset ℕ → ℕ} {H L : ℕ}
    (hl : 0 < L) (hh : 1 < H) (hq : H ≤ q) (ht : H^2*3^s.card < 4^s.card)
    (hp : ∀ p ∈ s, p.Prime ∧ p ∣ q) (hs : Separate s (fun i => (A i : ZMod q))) :
    ∃ t : ℕ, t < q ∧ ∀ y : ℕ, ∃ i ∈ s.powerset,
      H*((y+(1+t*L)*A i)%(q*L)) < 6*(q*L) := by
  obtain ⟨t,h⟩ := uniform (fun i => ↑(A i/L)) hh hq ht hp hs
  refine ⟨t.val,t.val_lt,fun y => ?_⟩
  obtain ⟨i,hi,hj⟩ := h ↑(y/L)
  exact ⟨i,hi,digit_shift t hl hq hj⟩

end Steps.Grid
