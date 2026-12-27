import Steps.Resultant

/-! The prime input can always be made on the original polynomial. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial
open Filter

variable {F f : ℤ[X]} {c M K : ℤ} {p : ℕ}

lemma Affine.one_root (h : Affine F f c M K) (hm : M = F.eval c*K)
    (hp : IsCoprime M (p:ℤ)) (hp' : 0 < p) {u : ℕ} (hu : SimpleAt F p u) :
    ∃ x : ℕ, c+M*x ≡ u [ZMOD (p:ℤ)] ∧ SimpleAt f p x := by
  obtain ⟨x,_,he⟩ := solve_linear hp' hp (u-c)
  have he' : c+M*x ≡ u [ZMOD (p:ℤ)] := by
    simpa only [add_sub_cancel] using he.add_left c
  obtain ⟨hf,hd,_⟩ := h.2 x
  rw [hm] at hp
  refine ⟨x,he',?_,?_⟩
  · apply hp.of_mul_left_left.symm.dvd_of_dvd_mul_left
    rw [← hf,← Int.modEq_zero_iff_dvd]
    exact (respects _ he').trans (Int.modEq_zero_iff_dvd.mpr hu.1)
  rw [hd]
  exact hp.of_mul_left_right.mul_left (coprime_shift hu.2 (respects _ he'.symm))

lemma Affine.split (h : Affine F f c M K) (hm : M = F.eval c*K)
    (hp : IsCoprime M (p:ℤ)) (hs : Split F p) : Split f p := by
  obtain ⟨hp',u,v,hu,hv,hn⟩ := hs
  obtain ⟨x,hx,h₁⟩ := h.one_root hm hp hp'.pos hu
  obtain ⟨y,hy,h₂⟩ := h.one_root hm hp hp'.pos hv
  refine ⟨hp',x,y,h₁,h₂,fun e => hn (Int.natCast_modEq_iff.mp ?_)⟩
  exact hx.symm.trans ((((Int.natCast_modEq_iff.mpr e).mul_left M).add_left c).trans hy)

def PrimeInput (F : ℤ[X]) : Prop :=
  ∀ R : ℤ, R ≠ 0 → ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∃ s : Finset ℕ, s.card = 6*n ∧
    ∀ p ∈ s, Split F p ∧ p ≤ n^A ∧ IsCoprime R (p:ℤ)

lemma Affine.supply {k : ℕ} (h : Affine F f c M K) (hm : M = F.eval c*K)
    (hM : M ≠ 0) (hd : (derivative F).eval c ≠ 0)
    (hk : 2 ≤ k) (hs : PrimeInput F) : Supply f k := by
  have hz : K ≠ 0 := fun he => hM (by rw [hm,he,mul_zero])
  have he : ↑k*eval 0 (derivative f) ≠ 0 := by
    rw [(h.2 0).2.1,mul_zero,add_zero]
    exact mul_ne_zero (by exact_mod_cast (show k ≠ 0 by omega)) (mul_ne_zero hz hd)
  obtain ⟨A,hA⟩ := hs _ (mul_ne_zero hM he)
  refine ⟨A,?_⟩
  filter_upwards [hA] with n hn
  obtain ⟨s,hc,hp⟩ := hn
  refine ⟨s,hc,fun p h' => ?_⟩
  obtain ⟨ht,hl,hg⟩ := hp p h'
  exact ⟨h.split hm hg.of_mul_left_left ht,hl,hg.of_mul_left_right⟩

end Steps.Grid
