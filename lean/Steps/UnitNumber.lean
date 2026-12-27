import Steps.Basic
import Mathlib.Data.Nat.Totient

/-! Cardinality of the positive representatives of the reduced residue classes. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

def units (b : ℕ) : Finset ℕ := (range (b+1)).filter (fun j => 0 < j ∧ j.Coprime b)

lemma mem_units {j b : ℕ} : j ∈ units b ↔ 0 < j ∧ j ≤ b ∧ j.Coprime b := by
  simp only [units, mem_filter, mem_range, Nat.lt_succ_iff]
  tauto

lemma one_unit {b : ℕ} (hb : 0 < b) : 1 ∈ units b :=
  mem_units.mpr ⟨by decide, hb, Nat.coprime_one_left _⟩

lemma eq_unit {i j b : ℕ} (hi : i ∈ units b) (hj : j ∈ units b)
    (he : i ≡ j [MOD b]) : i = j := by
  obtain ⟨hi,hi',_⟩ := mem_units.mp hi
  obtain ⟨hj,hj',_⟩ := mem_units.mp hj
  have h : i-1 ≡ j-1 [MOD b] := Nat.ModEq.add_right_cancel' 1
    (by rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj])
  have := h.eq_of_lt_of_lt (by omega) (by omega)
  omega

lemma positive_rep {q t : ℕ} (hq : 0 < q) (ht : 0 < t) :
    ∃ r : ℕ, 0 < r ∧ r ≤ q ∧ r ≤ t ∧ r ≡ t [MOD q] := by
  refine ⟨(t-1)%q+1,by omega,Nat.mod_lt _ hq,by have := Nat.mod_le (t-1) q; omega,?_⟩
  simpa [Nat.sub_add_cancel ht] using (Nat.mod_modEq (t-1) q).add_right 1

lemma solve_mod {p b : ℕ} (hp : 0 < p) (h : b.Coprime p) (r : ℕ) :
    ∃ i < p, i*b ≡ r [MOD p] := by
  let f : Fin p → Fin p := fun i => ⟨i.val*b % p, Nat.mod_lt _ hp⟩
  have hinj : Function.Injective f := by
    intro i j he
    have ht : i.val*b ≡ j.val*b [MOD p] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime h.symm.gcd_eq_one ht).eq_of_lt_of_lt
      i.isLt j.isLt)
  obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨r%p,Nat.mod_lt _ hp⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

lemma slot {p b : ℕ} (hp : 0 < p) (hc : p.Coprime b) (a : ℕ) :
    ∃ i < p, p ∣ a+i*b := by
  obtain ⟨i,hi,he⟩ := solve_mod hp hc.symm (p-a%p)
  refine ⟨i,hi,Nat.dvd_of_mod_eq_zero ?_⟩
  have hr := Nat.mod_lt a hp
  change (a+i*b)%p = 0
  rw [Nat.add_mod, show i*b%p = _ from he, Nat.add_mod_mod,
    Nat.add_sub_of_le hr.le, Nat.mod_self]

lemma units_card (b : ℕ) : (units b).card = b.totient := by
  have he : units b = (Finset.Ico 1 (1+b)).filter (b.Coprime ·) := by
    ext i
    rw [mem_units,mem_filter,mem_Ico,coprime_comm]
    omega
  rw [he,Nat.filter_coprime_Ico_eq_totient]

end Steps.Slope
