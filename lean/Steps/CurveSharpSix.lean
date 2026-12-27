import Steps.CurveLeadBudget
import Steps.CurveThinSize

/-! Combine the small leading coefficient and three-power linear test. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a X Z A C : ℤ}
  {m b K N U J Q : ℕ} {p q : ℕ → ℤ}

lemma separated_three {p : ℕ} {r s : ℤ} (hu : (r-s).natAbs ≤ U)
    (hd : U^3 < b*Q^3) (hl : Q ≤ p) (hp : IsCoprime (p:ℤ) (b:ℤ))
    (he : r ≡ s [ZMOD p]) (hn : r ≠ s) : ¬ b ∣ (r-s).natAbs^3 := by
  intro hb
  have hv : p ∣ (r-s).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp he.symm)
  have hc : p.Coprime b := by simpa using Int.isCoprime_iff_nat_coprime.mp hp
  have h₁ := hc.symm.pow_right 3
  have h₂ := h₁.mul_dvd_of_dvd_of_dvd hb (pow_dvd_pow_of_dvd hv 3)
  have h₃ := Nat.le_of_dvd (Nat.pow_pos (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn))) h₂
  exact hd.not_ge (((Nat.mul_le_mul_left b (Nat.pow_le_pow_left hl 3)).trans h₃).trans
    (Nat.pow_le_pow_left hu _))

theorem sharp_six (hb : 0 < b) (hM : b ≤ m^4) (hw : U ≤ m^4)
    (hd : Rate m N) (hc : IsCoprime (b:ℤ) a)
    (h : Fits S u y ((m^4:ℕ):ℤ)) (hu : Set.InjOn u (S : Set ι))
    (hg : ∀ i ∈ S, ∀ l ∈ S, (u i-u l).natAbs ≤ U)
    (hs : ∀ i ∈ S, ∀ l ∈ S, u i ≠ u l → Q ≤ (u i-u l).natAbs)
    (hr : ∀ i ∈ S, (residual Z A C (u i) (y i)).natAbs ≤ J)
    (hh : 3*J*U^4 < b*Z.natAbs*Q^2)
    (h₁ : ∀ i ∈ S, ∀ l ∈ S, u i ≠ u l → ¬ b ∣ (u i-u l).natAbs^3)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hf : ThinFlat 6 S u y) : S.card ≤ 21*N := by
  have hn : 1 ≤ N := (Nat.pow_pos (by decide)).trans_le (hd.prices hb hM)
  refine (descend (j:=2) hd.charges ?_ h hu (by decide)
    (widen (n:=6) (by decide) hf)).trans (by omega)
  intro R hR hu' p q hq' hq
  by_cases ht : 3 ≤ R.card
  · by_cases hp : p 3 = 0
    · by_cases hv : p 2 = 0
      · have := (linear_count hb hc hu' (fun i hi l hl => h₁ i (hR hi) l (hR hl))
          (fun i hi => he i (hR hi)) hq' hq hp hv).trans
          ((Nat.pow_le_pow_left (by decide : 3 ≤ 5) _).trans (hd.prices hb hM))
        omega
      have := quad_index hb hM hw hd hu' (fun _ hi _ hj => hg _ (hR hi) _ (hR hj))
        (fun _ hi _ hj => hs _ (hR hi) _ (hR hj)) (fun _ hi => hr _ (hR hi)) hh
        (fun _ hi => he _ (hR hi)) hq' hq hp hv ht
      omega
    have hf' : ThinFlat 6 R u y := fun w hw' => hf w (fun i => hR (hw' i))
    have := rule_cubic hu' hf' hq' hq hp
    omega
  omega

lemma min_gap {p : ℕ} {r s : ℤ} (hl : Q ≤ p)
    (he : r ≡ s [ZMOD p]) (hn : r ≠ s) : Q ≤ (r-s).natAbs := by
  have hv : p ∣ (r-s).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp he.symm)
  exact hl.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)) hv)

theorem sharp_slice (hb : 0 < b) (hM : b ≤ m^4) (hw : U ≤ m^4)
    (hd : Rate m N) (hc : IsCoprime (b:ℤ) a)
    (h : Fits S u y ((m^4:ℕ):ℤ)) (hu : Set.InjOn u (S : Set ι))
    (hg : ∀ i ∈ S, ∀ l ∈ S, (u i-u l).natAbs ≤ U)
    (hr : ∀ i ∈ S, (residual Z A C (u i) (y i)).natAbs ≤ J)
    (hh : 3*J*U^4 < b*Z.natAbs*Q^2) (h₁ : U^3 < b*Q^3)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hv : ∀ w : Fin 6 → ι, (∀ i, w i ∈ S) → |(narrow u y w).det| < (b:ℤ)*(Q:ℤ)^15) :
    Slice S u y b Q N := by
  intro R hs p hl hp hz n g hf he' x t hx ht hcop
  have hu' := hu.mono (show (R:Set ι) ⊆ S from hs)
  have h' : Fits R u y ((m^4:ℕ):ℤ) := ⟨h.1,fun _ hi => h.2 _ (hs hi)⟩
  refine sharp_six hb hM hw hd hc h' hu' (fun _ hi _ hj => hg _ (hs hi) _ (hs hj))
    (fun i hi l hl' => min_gap hl (hz _ hi _ hl')) (fun _ hi => hr _ (hs hi)) hh
    (fun i hi l hl' => separated_three (hg _ (hs hi) _ (hs hl')) h₁ hl hp (hz _ hi _ hl'))
    (fun _ hi => he _ (hs hi)) ?_
  intro w hw'
  have hd' := thin_multiple (n:=6) (by decide) he (w:=w) (fun i => hs (hw' i))
  rw [one_thin] at hd'
  have hp' : IsCoprime ((b:ℤ)^1) ((p:ℤ)^15) := hp.symm.pow
  rw [pow_one] at hp'
  have hgain := thin_gain (d:=6) (e:=14) (by decide) (by decide) hf he' hx ht hcop hw'
  refine vanish (hp'.mul_dvd hd' hgain) ?_
  exact (hv w (fun i => hs (hw' i))).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) _) (by positivity))

end

end Steps.Curve
