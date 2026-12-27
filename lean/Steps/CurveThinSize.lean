import Steps.CurveThinGain
import Steps.CurveCubic

/-! Fine determinant bounds and local occupancy after adding the prime modulus. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
open Matrix

section

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {U V : ℤ} {n : ℕ}

def thinVol (n : ℕ) (U V : ℤ) := (n.factorial:ℤ)*∏ j : Fin n, thin U V j.val

lemma thin_bound (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ V)
    {w : Fin n → ι} (hw : ∀ i, w i ∈ S) :
    |(narrow u y w).det| ≤ thinVol n U V := by
  refine det_columns _ _ (fun i j => ?_)
  change |thin _ _ _| ≤ _
  simp only [thin]
  split_ifs
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx _ (hw i)) _
  rw [abs_mul,abs_pow]
  exact mul_le_mul (hy _ (hw i)) (pow_le_pow_left₀ (abs_nonneg _) (hx _ (hw i)) _)
    (by positivity) ((abs_nonneg _).trans (hy _ (hw i)))

lemma thinVolEight (U V : ℤ) : thinVol 8 U V = (Nat.factorial 8:ℤ)*U^13*V^5 := by
  norm_num [thinVol,thin,Fin.prod_univ_succ]
  ring

end

variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a X M : ℤ} {b Q N U j e c : ℕ}

lemma separated_four {p : ℕ} {r s : ℤ} (hu : (r-s).natAbs ≤ U)
    (hd : U^4 < b*Q^4) (hl : Q ≤ p) (hp : IsCoprime (p:ℤ) (b:ℤ))
    (he : r ≡ s [ZMOD p]) (hn : r ≠ s) : ¬ b ∣ (r-s).natAbs^4 := by
  intro hb
  have hv : p ∣ (r-s).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp he.symm)
  have hc : p.Coprime b := by simpa using Int.isCoprime_iff_nat_coprime.mp hp
  have h₁ := hc.symm.pow_right 4
  have h₂ := h₁.mul_dvd_of_dvd_of_dvd hb (pow_dvd_pow_of_dvd hv 4)
  have h₃ := Nat.le_of_dvd (Nat.pow_pos (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn))) h₂
  exact hd.not_ge (((Nat.mul_le_mul_left b (Nat.pow_le_pow_left hl 4)).trans h₃).trans
    (Nat.pow_le_pow_left hu _))

theorem thin_slice
    (hj : j ≤ 4) (hw : ∑ i : Fin (4+j), (Ioi i).card = e+1) (hc : thinCols (4+j) b = (b:ℤ)^c)
    (hb : 0 < b) (ha : IsCoprime (b:ℤ) a)
    (hd : Charges M N) (hk : 4^b.primeFactors.card ≤ N)
    (h : Fits S u y M) (hu : Set.InjOn u (S : Set ι))
    (hp : ∀ i ∈ S, ∀ l ∈ S, (u i-u l).natAbs ≤ U) (h₀ : U^4 < b*Q^4)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hv : ∀ w : Fin (4+j) → ι, (∀ i, w i ∈ S) →
      |(narrow u y w).det| < (b:ℤ)^c*(Q:ℤ)^(e+1)) :
    Slice S u y b Q N := by
  intro R hr p hl hp' hz n g hf he' x t hx ht hcop
  have hu' := hu.mono (show (R:Set ι) ⊆ S from hr)
  have hh : Fits R u y M := ⟨h.1,fun _ hi => h.2 _ (hr hi)⟩
  have hn : 1 ≤ N := (Nat.pow_pos (by decide)).trans_le hk
  refine (count_narrow (j:=j) hb ha hd hk hh hu' ?_ (fun _ hi => he _ (hr hi))
    (by omega) ?_).trans (by omega)
  · intro i hi l hl'
    exact separated_four (hp _ (hr hi) _ (hr hl')) h₀ hl hp' (hz _ hi _ hl')
  intro w hw'
  have hd' := thin_multiple (by omega : 4+j ≤ 8) he (w:=w) (fun i => hr (hw' i))
  rw [hc] at hd'
  refine vanish (hp'.symm.pow.mul_dvd hd'
    (thin_gain (by omega : 0 < 4+j) hw hf he' hx ht hcop hw')) ?_
  exact (hv w (fun i => hr (hw' i))).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) _) (by positivity))

end

end Steps.Curve
