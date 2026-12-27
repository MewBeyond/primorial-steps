import Steps.ClearBezout

/-! All prime distribution hypotheses concern only F. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial
open Filter

lemma stride {a R : ℤ} {m : ℕ} (ha : a ≠ 0) (hr : R ≠ 0) (hm : 0 < m) :
    ∃ M : ℕ, 0 < M ∧ m ∣ M ∧ ∃ K : ℤ, R ∣ K ∧ (M:ℤ) = a*K := by
  have h₁ := Int.natAbs_pos.mpr ha
  have h₂ := Int.natAbs_pos.mpr hr
  refine ⟨m*(a.natAbs*R.natAbs)^2,by positivity,dvd_mul_right ..,a*R^2*m,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Int.natCast_natAbs,Int.natCast_natAbs,
    mul_pow,sq_abs,sq_abs]
  ring

theorem prepare {F : ℤ[X]} {k m : ℕ} (a : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (hd : 2 ≤ F.natDegree) (hf : Reduced F) (hp : PrimeInput F) :
    ∃ c M : ℕ, c ≡ a [MOD m] ∧ 0 < M ∧ m ∣ M ∧ F.eval (c:ℤ) ≠ 0 ∧
      ∃ f : ℤ[X], Prepared f k ∧ ∀ x : ℕ, F.eval (↑(c+M*x):ℤ) = F.eval (c:ℤ)*f.eval (x:ℤ) := by
  obtain ⟨R,hR,hb⟩ := constant_bezout hf
  obtain ⟨c,hc,hd',s,hs,hg⟩ := affine_base (a := a) hm hd
  have hv : F.eval (c:ℤ) ≠ 0 := right_ne_zero_of_mul hs.ne'
  obtain ⟨M,hM,hm',K,hr,he⟩ := stride hv hR hm
  obtain ⟨f,hf'⟩ := normalize hv he
  have ht := hf'.supply he (Int.ofNat_ne_zero.mpr hM.ne') hd' hk hp
  exact ⟨c,M,hc,hM,hm',hv,f,⟨hf'.1,ht,hf'.growth hM hb hr hs hg⟩,fun x => by
    rw [Nat.cast_add,Nat.cast_mul];exact (hf'.2 _).1⟩

end Steps.Grid
