import Steps.LineScale

/-! The extremal real part on a family need not be attained. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
open DirichletCharacter

def levels (S : Set ℕ) : Set ℝ :=
  {x | x = 1/2 ∨ ∃ (q : ℕ) (_ : NeZero q), q ∈ S ∧
    ∃ (χ : DirichletCharacter ℂ q) (z : ℂ),
      1/2 < z.re ∧ z.re < 1 ∧ LFunction χ z = 0 ∧ z.re = x}

def edge (S : Set ℕ) : ℝ := sSup (levels S)

variable {S : Set ℕ} {q : ℕ}

lemma half_level (S : Set ℕ) : (1/2:ℝ) ∈ levels S := Or.inl rfl

lemma levels_bound (S : Set ℕ) : (1:ℝ) ∈ upperBounds (levels S) := by
  rintro x (rfl|⟨q,hq,_,χ,z,_,hu,_,rfl⟩)
  · norm_num
  exact hu.le

lemma edge_upper (S : Set ℕ) : edge S ≤ 1 :=
  csSup_le ⟨_,half_level S⟩ (levels_bound S)

lemma below_edge {x : ℝ} (hx : x ∈ levels S) : x ≤ edge S :=
  le_csSup ⟨1,levels_bound S⟩ hx

lemma edge_lower (S : Set ℕ) : 1/2 ≤ edge S := below_edge (half_level S)

lemma free_of_edge [NeZero q] (hq : q ∈ S) {τ : Line} (ht : edge S ≤ τ.val) :
    RightOf τ q := by
  intro χ z hl hu hz
  have he : z.re ∈ levels S := Or.inr ⟨q,inferInstance,hq,χ,z,
    τ.property.1.trans_lt hl,hu,hz,rfl⟩
  exact (not_lt_of_ge ((below_edge he).trans ht)) hl

theorem edge_iff (S : Set ℕ) :
    edge S = 1/2 ↔ ∀ (q : ℕ) [NeZero q], q ∈ S → RightFree q := by
  refine ⟨fun h _ _ hq => free_of_edge hq (τ:=mid) h.le,fun h =>
    le_antisymm (csSup_le ⟨_,half_level S⟩ ?_) (edge_lower S)⟩
  rintro x (rfl|⟨q,hq,hs,χ,z,hl,hu,hz,rfl⟩)
  · exact le_rfl
  exact (h q hs χ z hl hu hz).elim

def Exhausts (bs : ℕ → ℕ) (S : Set ℕ) :=
  (∀ᶠ n in atTop, 0 < bs n ∧ bs n ∈ S) ∧
  ∀ (q : ℕ) [NeZero q], q ∈ S → ∀ (χ : DirichletCharacter ℂ q) (z : ℂ),
    1/2 < z.re → z.re < 1 → LFunction χ z = 0 →
      ∀ᶠ n in atTop, q ∣ bs n ∧ truncation χ (bs n) z ≠ 0

end

end Steps.Inverse
