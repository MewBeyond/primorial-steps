import Steps.BoxSlope
import Steps.BoxAltGrid

/-! A criterion for the eight-column determinant with one tangent correction. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ}
  {a b X T U V W D A C : ℤ}

lemma tilt_columns (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ V)
    (ht : ∀ i ∈ S, |D*y i+A*u i+C| ≤ W) {w : Fin 8 → ι} (hw : ∀ i, w i ∈ S)
    (i j : Fin 8) :
    |(table u y w * tiltMatrix D A C) i j| ≤ if j.val < 7 then entry U W j.val else entry U V j.val := by
  simp only [Matrix.mul_apply,table,tiltMatrix,Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun l => entry (u (w i)) (y (w i)) l * tilt D A C l j.val),tilt_step _ _ _ _ _ j.isLt]
  exact tilt_bound (hx _ (hw i)) (hy _ (hw i)) (ht _ (hw i)) _

lemma tilt_cost (U V W : ℤ) :
    ∏ j : Fin 8, (if j.val < 7 then entry U W j.val else entry U V j.val) =
      U^12*W^3*V := by
  norm_num [Fin.prod_univ_succ,entry]
  ring

lemma tilt_total (Z : Matrix (Fin 8) (Fin 8) ℤ)
    (h : ∀ i j, |Z i j| ≤ if j.val < 7 then entry U W j.val else entry U V j.val) :
    |Z.det| ≤ (Nat.factorial 8:ℤ)*U^12*W^3*V := by
  have ht := det_columns Z _ h
  rw [tilt_cost,← mul_assoc,← mul_assoc] at ht
  exact ht

lemma factor_tilt {n : ℕ} (Z H : Matrix (Fin n) (Fin n) ℤ) {d c : ℤ}
    (he : H.det = d) (h : |(Z*H).det| ≤ c) : |Z.det*d| ≤ c := by
  rw [Matrix.det_mul,he] at h
  exact h

lemma tilt_flat (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ V)
    (ht : ∀ i ∈ S, |D*y i+A*u i+C| ≤ W) (hD : 0 < D)
    (he : ∀ i ∈ S, equation a b X T (u i) (y i))
    (hv : (Nat.factorial 8:ℤ)*U^12*W^3*V < b^2*D^3) : Flat 8 S u y := by
  intro w hw
  have hd := multiple (by decide) (.inl le_rfl) he hw
  rw [two_cols] at hd
  have ht' := tilt_total (table u y w * tiltMatrix D A C) (tilt_columns hx hy ht hw)
  have hu := factor_tilt (table u y w) (tiltMatrix D A C) (det_tilt _ _ _) ht'
  exact (mul_eq_zero.mp (vanish (mul_dvd_mul_right hd (D^3))
    (hu.trans_lt hv))).resolve_right (by positivity)

theorem Grid.tangent {S : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M K D : ℕ}
    (h : Grid S x t a b X T U V M) (hc : Nat.Coprime a b)
    (hd : Charges M K) (hk : 5^b.primeFactors.card ≤ K) (hb : U^5 < b)
    (hD : 0 < D) (ht : ∀ i ∈ S, |(D:ℤ)*(t i-T:ℤ)+A*(x i-X:ℤ)+C| ≤ (W:ℤ))
    (hv : Nat.factorial 8*U^12*W^3*V < b^2*D^3) : S.card ≤ K*10+11 := by
  obtain ⟨u,y,hm,hu,hx,hy,he,rfl,rfl⟩ := h.cast
  have hi : IsCoprime (b:ℤ) (a:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.symm)
  refine wide (j:=3) (by omega) hi hd hk hm hu (h.diameter hb) he (by decide) ?_
  exact tilt_flat hx hy ht (by exact_mod_cast hD) he (by exact_mod_cast hv)


end

end Steps.Box
