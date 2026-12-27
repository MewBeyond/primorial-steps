import Steps.AffineClean

/-! The fixed nonzero resultant can be replaced by any constant Bezout relation. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial
open Filter

def Bezout (F : ℤ[X]) (R : ℤ) : Prop :=
  ∀ x : ℤ, ∃ u v : ℤ, u*F.eval x + v*(derivative F).eval x = R

variable {F f : ℤ[X]} {K R : ℤ}

lemma Affine.regular {c M : ℤ} (h : Affine F f c M K) (hb : Bezout F R)
    (hr : R ∣ K) (x : ℤ) : IsCoprime ((derivative f).eval x) (f.eval x) := by
  obtain ⟨u,v,he⟩ := hb (c+M*x)
  obtain ⟨hf,hd,hk⟩ := h.2 x
  obtain ⟨i,j,hj⟩ := hk.of_isCoprime_of_dvd_left hr
  rw [hd]
  refine hk.mul_left ⟨i*v,i*u*F.eval c+j,?_⟩
  rw [hf] at he
  rw [← he] at hj
  linear_combination hj

lemma Affine.growth {c M : ℕ} (h : Affine F f c M K) (hm : 0 < M) (hb : Bezout F R)
    (hr : R ∣ K) {s : ℤ} (hs : 0 < s*F.eval (c:ℤ))
    (hg : ∀ u : ℤ, ∀ᶠ x : ℕ in atTop, u*x ≤ s*F.eval (x:ℤ)) :
    ∃ e : ℕ, ∀ᶠ x in atTop, Regular f e x := by
  obtain ⟨e,he⟩ := power_bound f
  obtain ⟨t,ht⟩ := eventually_atTop.1 (hg (s*F.eval (c:ℤ)))
  refine ⟨e,?_⟩
  filter_upwards [he,eventually_ge_atTop t] with x hx hx'
  have hl : x ≤ c+M*x := by nlinarith
  have h' := (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hl) hs.le).trans
    (ht _ (hx'.trans hl))
  have hi : (x:ℤ) ≤ f.eval (x:ℤ) := by
    rw [Nat.cast_add,Nat.cast_mul,(h.2 _).1,← mul_assoc] at h'
    exact le_of_mul_le_mul_left h' hs
  have eq := Int.natAbs_of_nonneg ((Int.natCast_nonneg x).trans hi)
  exact ⟨_,by omega,hx,eq.symm,eq.symm ▸ h.regular hb hr x⟩

end Steps.Grid
