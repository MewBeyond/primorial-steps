import Steps.FamilyInput

/-! The product of the individual full parts and the full part of the product. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

noncomputable def part (k x : ℕ) : ℕ :=
  Nat.findGreatest (fun d => Full k d ∧ d ∣ x) x

noncomputable def parts (m k x : ℕ) : ℕ :=
  ∏ i ∈ range m, part k (x+i)

lemma part_spec {x : ℕ} (k : ℕ) (hx : 0 < x) :
    Full k (part k x) ∧ part k x ∣ x := by
  have hu : Full k 1 := by simpa using (full_power (k := k) (by decide : 0 < 1))
  exact Nat.findGreatest_spec (P := fun d => Full k d ∧ d ∣ x) (show 1 ≤ x from hx) ⟨hu,one_dvd x⟩

lemma le_part {x a k : ℕ} (hx : 0 < x) (ha : Full k a) (h : a ∣ x) :
    a ≤ part k x :=
  Nat.le_findGreatest (Nat.le_of_dvd hx h) ⟨ha,h⟩

lemma parts_full {x : ℕ} (m k : ℕ) (hx : 0 < x) : Full k (parts m k x) := by
  induction m with
  | zero => simpa [parts] using (full_power (k := k) (by decide : 0 < 1))
  | succ m ih =>
    rw [parts,prod_range_succ]
    exact full_mul ih (part_spec _ (by omega)).1

lemma parts_le {x : ℕ} (m k : ℕ) (hx : 0 < x) : parts m k x ≤ part k (form m x 1) := by
  have hF : 0 < form m x 1 := prod_pos fun _ _ => by omega
  refine le_part hF (parts_full _ _ hx) (prod_dvd_prod_of_dvd _ _ ?_)
  intro i _
  rw [mul_one]
  exact (part_spec k (by omega : 0 < x+i)).2

lemma pair_lower {x a b m k : ℕ} (hx : 0 < x) (hm : 2 ≤ m)
    (ha : a^k ∣ x) (hb : b^k ∣ x+1) : (a*b)^k ≤ parts m k x := by
  induction m,hm using Nat.le_induction with
  | base =>
    have hp := Nat.pos_of_dvd_of_pos ha hx
    have hq := Nat.pos_of_dvd_of_pos hb (by omega)
    have hi : Full k (a^k) := ⟨hp,fun p h hd => pow_dvd_pow_of_dvd (h.dvd_of_dvd_pow hd) _⟩
    have hj : Full k (b^k) := ⟨hq,fun p h hd => pow_dvd_pow_of_dvd (h.dvd_of_dvd_pow hd) _⟩
    rw [mul_pow,parts,prod_range_succ,prod_range_one,add_zero]
    exact Nat.mul_le_mul (le_part hx hi ha) (le_part (by omega) hj hb)
  | succ n _ ih =>
    rw [parts,prod_range_succ]
    exact ih.trans (Nat.le_mul_of_pos_right _ (part_spec _ (by omega)).1.1)

theorem unbounded_parts {m k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k) (hc : Matched k)
    (R : ℕ) (hR : 0 < R) :
    ∃ x : ℕ, R ≤ x ∧ R*x^k ≤ (parts m k x)^(k-1) ∧
      parts m k x ≤ part k (form m x 1) := by
  obtain ⟨x,a,b,hx,ha,hb,hh⟩ := large_pair hk hc R hR
  have hp := hR.trans_le hx
  refine ⟨x,hx,?_,parts_le _ _ hp⟩
  apply le_trans _ (Nat.pow_le_pow_left (pair_lower hp hm ha hb) (k-1))
  rw [pow_right_comm]
  apply le_trans _ (Nat.pow_le_pow_left hh k)
  rw [mul_pow R]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)

end Steps.Spacing
