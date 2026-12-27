import Steps.FiniteGain

/-! Reduction of rational numbers at primes avoiding denominators, with integral representatives. -/

namespace Steps.Factors

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid

def Red (p : ℕ) (x : ℚ) (y : ℤ) :=
  ∃ d b : ℤ, IsCoprime d (p:ℤ) ∧ (d:ℚ)*x = b ∧ b ≡ d*y [ZMOD (p:ℤ)]

variable {p : ℕ} {x y : ℚ} {r s : ℤ}

lemma Red.integer (p : ℕ) (r : ℤ) : Red p r r :=
  ⟨1,r,isCoprime_one_left,by simp,by simp⟩

lemma Red.add (h : Red p x r) (g : Red p y s) : Red p (x+y) (r+s) := by
  obtain ⟨a,b,ha,hb,h₁⟩ := h
  obtain ⟨c,d,hc,hd,h₂⟩ := g
  refine ⟨a*c,c*b+a*d,ha.mul_left hc,?_,?_⟩
  · push_cast
    rw [← hb,← hd]
    ring
  rw [show a*c*(r+s)=c*(a*r)+a*(c*s) by ring]
  exact (h₁.mul_left _).add (h₂.mul_left _)

lemma Red.mul (h : Red p x r) (g : Red p y s) : Red p (x*y) (r*s) := by
  obtain ⟨a,b,ha,hb,h₁⟩ := h
  obtain ⟨c,d,hc,hd,h₂⟩ := g
  refine ⟨a*c,b*d,ha.mul_left hc,?_,?_⟩
  · push_cast
    rw [← hb,← hd]
    ring
  rw [show a*c*(r*s)=a*r*(c*s) by ring]
  exact h₁.mul h₂

lemma Red.sub (h : Red p x r) (g : Red p y s) : Red p (x-y) (r-s) := by
  simpa [sub_eq_add_neg] using h.add ((Red.integer p (-1)).mul g)

lemma Red.zero (h : Red p 0 r) : (p:ℤ) ∣ r := by
  obtain ⟨a,b,ha,hb,h₁⟩ := h
  have he : b = 0 := by simpa using hb.symm
  rw [he] at h₁
  exact ha.symm.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp h₁.symm)

lemma Red.unique (h : Red p x r) (g : Red p x s) : r ≡ s [ZMOD (p:ℤ)] := by
  have he := g.sub h
  rw [sub_self] at he
  exact Int.modEq_iff_dvd.mpr he.zero

lemma Red.congr (h : Red p x r) (e : r ≡ s [ZMOD (p:ℤ)]) : Red p x s := by
  obtain ⟨a,b,ha,hb,h₁⟩ := h
  exact ⟨a,b,ha,hb,h₁.trans (e.mul_left _)⟩

lemma Red.evaluate (h : Red p x r) (F : ℤ[X]) :
    Red p ((F.map (Int.castRingHom ℚ)).eval x) (F.eval r) := by
  induction F using Polynomial.induction_on with
  | C c => simpa using Red.integer p c
  | add f g hf hg => simpa using hf.add hg
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,Polynomial.map_mul,map_X,eval_mul,eval_mul,eval_X,eval_X]
    exact ih.mul h

end Steps.Factors
