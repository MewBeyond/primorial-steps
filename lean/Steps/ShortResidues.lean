import Steps.TwistGcd

/-! The number of visits to an interval of residues in a complete linear sweep. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical

variable {q : ℕ} [NeZero q]

def hit (r : ℕ) (x : ZMod q) : ℕ := if x.val < r then 1 else 0

lemma sum_hit {r : ℕ} (h : r ≤ q) : ∑ x : ZMod q, hit r x = r := by
  unfold hit
  rw [sum_boole,Nat.cast_id]
  apply Eq.trans _ (card_range r)
  refine card_bij' (fun a _ => a.val) (fun a _ => (a:ZMod q)) ?_ ?_ ?_ ?_
  · exact fun a ha => mem_range.mpr (mem_filter.mp ha).2
  · intro a ha
    have ht := mem_range.mp ha
    exact mem_filter.mpr ⟨mem_univ _,(ZMod.val_natCast_of_lt (ht.trans_le h)).trans_lt ht⟩
  · exact fun _ _ => ZMod.natCast_zmod_val _
  exact fun _ ha => ZMod.val_natCast_of_lt ((mem_range.mp ha).trans_le h)

lemma orbit_residue (b u t : ZMod q) :
    (b+t*u).val ≡ b.val [MOD q.gcd u.val] := by
  have hh : (b+t*u).val ≡ b.val+t.val*u.val [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  apply (hh.of_dvd (Nat.gcd_dvd_left q u.val)).trans
  simpa using (modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right q u.val) t.val)).add_left b.val

lemma digit_lt (u t : ZMod q) : t.val/(q/q.gcd u.val) < q.gcd u.val := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd := Nat.gcd_dvd_left q u.val
  have hh := Nat.div_pos (Nat.le_of_dvd hp hd) (Nat.gcd_pos_of_pos_left u.val hp)
  rw [Nat.div_lt_iff_lt_mul hh,Nat.mul_div_cancel' hd]
  exact t.val_lt

lemma label_injective (b u : ZMod q) :
    Function.Injective (fun t : ZMod q => (b+t*u).val+t.val/(q/q.gcd u.val)) := by
  intro s t he
  have hd := (orbit_residue b u s).trans (orbit_residue b u t).symm
  have hh := (hd.add_left_cancel (congrArg (· % q.gcd u.val) he)).eq_of_lt_of_lt (digit_lt u s) (digit_lt u t)
  have he' : b+s*u=b+t*u := ZMod.val_injective q (Nat.add_right_cancel (he.trans
    (congrArg ((b+t*u).val + ·) hh.symm)))
  have ht : s.val*u.val ≡ t.val*u.val [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using (add_left_cancel he' : s*u=t*u)
  have hm := ht.cancel_right_div_gcd (Nat.pos_of_ne_zero (NeZero.ne q))
  apply ZMod.val_injective
  let d := q/q.gcd u.val
  calc
    _ = d*(s.val/d)+s.val%d := (Nat.div_add_mod _ _).symm
    _ = d*(t.val/d)+t.val%d := congrArg₂ (·+·) (congrArg (d*·) hh) hm
    _ = _ := Nat.div_add_mod _ _

theorem linear_visits (b u : ZMod q) (r : ℕ) :
    ∑ t : ZMod q, hit r (b+t*u) ≤ r+q.gcd u.val := by
  unfold hit
  rw [sum_boole,Nat.cast_id]
  refine le_trans (card_le_card_of_injOn (fun t : ZMod q =>
    (b+t*u).val+t.val/(q/q.gcd u.val)) ?_ (label_injective b u).injOn)
    (card_range _).le
  intro t ht
  exact mem_range.mpr (Nat.add_lt_add (mem_filter.mp ht).2 (digit_lt u t))

end Steps.Grid
