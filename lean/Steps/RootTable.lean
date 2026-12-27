import Steps.JoinRoots

/-! One root modulo the full power for every row. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial

def Root (f : ℤ[X]) (m x : ℕ) := m ∣ (f.eval (x:ℤ)).natAbs

lemma root_iff (f : ℤ[X]) (m x : ℕ) : Root f m x ↔ (m:ℤ) ∣ f.eval x := by
  rw [Root,← Int.natCast_dvd_natCast,Int.dvd_natAbs]

lemma root_move {f : ℤ[X]} {m x y : ℕ} (h : Root f m y) (e : x ≡ y [MOD m]) :
    Root f m x := by
  rw [root_iff,← Int.modEq_zero_iff_dvd] at h ⊢
  exact (respects _ (Int.natCast_modEq_iff.mpr e)).trans h

lemma table_row {f : ℤ[X]} {s : Finset ℕ} {k : ℕ} (hp : ∀ p ∈ s, p.Prime)
    (hk : 1 ≤ k) {g : ℕ → ℕ} (hg : ∀ p ∈ s, SimpleAt f p (g p)) :
    ∃ a : ℕ, Root f ((∏ p ∈ s,p)^k) a ∧ ∀ p ∈ s, a ≡ g p [MOD p] := by
  have h (p : ℕ) : ∃ u, p ∈ s → u ≡ g p [MOD p] ∧ Root f (p^k) u := by
    by_cases hh : p ∈ s
    · obtain ⟨x,_,hx,hd⟩ := lift_root (hp p hh).pos (hg p hh).1 (hg p hh).2 hk
      exact ⟨x,fun _ => ⟨Int.natCast_modEq_iff.mp hx,by rwa [root_iff,Nat.cast_pow]⟩⟩
    exact ⟨0,fun h' => (hh h').elim⟩
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice h
  obtain ⟨a,ha⟩ := join_table s k u hp
  refine ⟨a,power_product hp (fun p h => root_move (hu p h).2 (ha p h)),fun p h => ?_⟩
  exact ((ha p h).of_dvd (dvd_pow_self p (by omega))).trans (hu p h).1

lemma val_agree {q : ℕ} [NeZero q] {a b p : ℕ} (hd : p ∣ q)
    (he : p ∣ ((b:ZMod q)-a).val) : a ≡ b [MOD p] := by
  have h : a+((b:ZMod q)-a).val ≡ b [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,ZMod.natCast_zmod_val]
    ring
  exact (show a ≡ a+((b:ZMod q)-a).val [MOD p] by
    simpa using (Nat.modEq_zero_iff_dvd.mpr he).symm.add_left a).trans (h.of_dvd hd)

theorem root_table {f : ℤ[X]} {s : Finset ℕ} {k q : ℕ} [NeZero q]
    (hq : q = ∏ p ∈ s,p) (hs : ∀ p ∈ s, Split f p) (hk : 1 ≤ k) :
    ∃ A : Finset ℕ → ℕ, (∀ i, Root f (q^k) (A i)) ∧
      Separate s (fun i => (A i : ZMod q)) := by
  subst q
  obtain ⟨g,hg⟩ := local_rows hs
  obtain ⟨A,hA⟩ := Classical.axiomOfChoice (fun i => table_row
    (fun p hp => (hs p hp).1) hk (hg.1 i))
  refine ⟨A,fun i => (hA i).1,fun i _ j _ p hp he => hg.2 i j p hp ?_⟩
  exact ((hA i).2 p hp).symm.trans
    ((val_agree (dvd_prod_of_mem (fun p => p) hp) he).trans ((hA j).2 p hp))

end Steps.Grid
