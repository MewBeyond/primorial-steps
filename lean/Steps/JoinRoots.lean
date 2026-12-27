import Steps.LiftRoot

/-! Joining a binary table of simple roots. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial

def SimpleAt (f : ℤ[X]) (p u : ℕ) : Prop :=
  (p:ℤ) ∣ f.eval u ∧ IsCoprime ((derivative f).eval (u:ℤ)) (p:ℤ)

def Split (f : ℤ[X]) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ x y : ℕ, SimpleAt f p x ∧ SimpleAt f p y ∧ ¬ x ≡ y [MOD p]

def TwoRows (f : ℤ[X]) (s : Finset ℕ) (g : Finset ℕ → ℕ → ℕ) : Prop :=
  (∀ A p, p ∈ s → SimpleAt f p (g A p)) ∧
  (∀ A B p, p ∈ s → g A p ≡ g B p [MOD p] → (p ∈ A ↔ p ∈ B))

lemma local_rows {f : ℤ[X]} {s : Finset ℕ} (hs : ∀ p ∈ s, Split f p) :
    ∃ g, TwoRows f s g := by
  have h (p : ℕ) : ∃ xy : ℕ × ℕ, p ∈ s →
      SimpleAt f p xy.1 ∧ SimpleAt f p xy.2 ∧ ¬ xy.1 ≡ xy.2 [MOD p] := by
    by_cases hp : p ∈ s
    · obtain ⟨x,y,hxy⟩ := (hs p hp).2
      exact ⟨(x,y),fun _ => hxy⟩
    exact ⟨(0,0),fun h => (hp h).elim⟩
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice h
  refine ⟨fun A p => if p ∈ A then (u p).1 else (u p).2,?_,?_⟩
  · intro A p hp
    dsimp only
    split
    · exact (hu p hp).1
    exact (hu p hp).2.1
  intro A B p hp
  have hn := (hu p hp).2.2
  by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;>
    simp [ha,hb,hn,show ¬(u p).2 ≡ (u p).1 [MOD p] from fun h' => hn h'.symm]

lemma join_table (s : Finset ℕ) (k : ℕ) (u : ℕ → ℕ) (hp : ∀ p ∈ s, p.Prime) :
    ∃ a : ℕ, ∀ p ∈ s, a ≡ u p [MOD p^k] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p s hn ih =>
    have ht : ∀ t ∈ s, t.Prime := fun t h => hp t (mem_insert_of_mem h)
    obtain ⟨a,ha⟩ := ih ht
    have hc : Nat.Coprime (p^k) (∏ t ∈ s, t^k) := by
      refine Nat.Coprime.prod_right fun t h => Nat.coprime_pow_primes _ _
        (hp p (mem_insert_self ..)) (ht t h) ?_
      exact fun e => hn (e.symm ▸ h)
    obtain ⟨b,hb,he⟩ := Nat.chineseRemainder hc (u p) a
    refine ⟨b,fun t h => ?_⟩
    rcases mem_insert.mp h with rfl|h'
    · exact hb
    exact (he.of_dvd (dvd_prod_of_mem (fun j => j^k) h')).trans (ha t h')

end Steps.Grid
