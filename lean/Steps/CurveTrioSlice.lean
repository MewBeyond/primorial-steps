import Steps.CurveTrio

/-! Reduce a lifted eight-column class using a threshold independent of the lifting prime. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a X Z A C : ℤ}
  {m b K N U J Q D : ℕ} {p q : ℕ → ℤ}

theorem sharp_eight (hb : 0 < b) (hM : b ≤ m^4) (hw : U ≤ m^4)
    (hd : Rate m N) (hc : IsCoprime (b:ℤ) a)
    (h : Fits S u y ((m^4:ℕ):ℤ)) (hu : Set.InjOn u (S : Set ι))
    (hg : ∀ i ∈ S, ∀ l ∈ S, (u i-u l).natAbs ≤ U)
    (hs : 0 < D) (ht' : (2*D)^4 < b)
    (hr : ∀ i ∈ S, (residual Z A C (u i) (y i)).natAbs ≤ J)
    (hh : 3*J*U^4 < b*Z.natAbs*D^2)
    (h₁ : ∀ i ∈ S, ∀ l ∈ S, u i ≠ u l → ¬ b ∣ (u i-u l).natAbs^3)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hf : ThinFlat 8 S u y) : S.card ≤ 21*N := by
  have hn : 1 ≤ N := (Nat.pow_pos (by decide)).trans_le (hd.prices hb hM)
  refine (descend (j:=4) hd.charges ?_ h hu (by decide)
    (widen (n:=8) (by decide) hf)).trans (by omega)
  intro R hR hu' p q hq' hq
  by_cases ht : 3 ≤ R.card
  · by_cases hp : p 3 = 0
    · by_cases hv : p 2 = 0
      · have := (linear_count hb hc hu' (fun i hi l hl => h₁ i (hR hi) l (hR hl))
          (fun i hi => he i (hR hi)) hq' hq hp hv).trans
          ((Nat.pow_le_pow_left (by decide : 3 ≤ 5) _).trans (hd.prices hb hM))
        omega
      by_cases hl : 2*N < R.card
      · obtain ⟨W,hW,hw',hsep⟩ := outside_two hs
          (small_balls hb hM hd hc hu' (fun _ hi => he _ (hR hi)) hq' hq hp ht') hl
        have := quad_trio hb hM hw hd hu' (fun _ hi _ hj => hg _ (hR hi) _ (hR hj))
          hW hsep (fun _ hi => hr _ (hR hi)) hh
          (fun _ hi => he _ (hR hi)) hq' hq hp hv hw'
        omega
      omega
    have hf' : ThinFlat 8 R u y := fun w hw' => hf w (fun i => hR (hw' i))
    have := rule_cubic hu' hf' hq' hq hp
    omega
  omega

theorem trio_slice (hb : 0 < b) (hM : b ≤ m^4) (hw : U ≤ m^4)
    (hd : Rate m N) (hc : IsCoprime (b:ℤ) a)
    (h : Fits S u y ((m^4:ℕ):ℤ)) (hu : Set.InjOn u (S : Set ι))
    (hg : ∀ i ∈ S, ∀ l ∈ S, (u i-u l).natAbs ≤ U)
    (hr : ∀ i ∈ S, (residual Z A C (u i) (y i)).natAbs ≤ J)
    (hs₀ : 0 < D) (hh₀ : (2*D)^4 < b) (hh : 3*J*U^4 < b*Z.natAbs*D^2) (h₁ : U^3 < b*Q^3)
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hv : ∀ w : Fin 8 → ι, (∀ i, w i ∈ S) → |(narrow u y w).det| < (b:ℤ)^3*(Q:ℤ)^28) :
    Slice S u y b Q N := by
  intro R hs p hl hp hz n g hf he' x t hx ht hcop
  have hu' := hu.mono (show (R:Set ι) ⊆ S from hs)
  have h' : Fits R u y ((m^4:ℕ):ℤ) := ⟨h.1,fun _ hi => h.2 _ (hs hi)⟩
  refine sharp_eight hb hM hw hd hc h' hu' (fun _ hi _ hj => hg _ (hs hi) _ (hs hj))
    hs₀ hh₀ (fun _ hi => hr _ (hs hi)) hh
    (fun i hi l hl' => separated_three (hg _ (hs hi) _ (hs hl')) h₁ hl hp (hz _ hi _ hl'))
    (fun _ hi => he _ (hs hi)) ?_
  intro w hw'
  have hd' := thin_multiple (n:=8) (by decide) he (w:=w) (fun i => hs (hw' i))
  rw [three_thin] at hd'
  have hp' : IsCoprime ((b:ℤ)^3) ((p:ℤ)^28) := hp.symm.pow
  have hgain := thin_gain (d:=8) (e:=27) (by decide) (by decide) hf he' hx ht hcop hw'
  refine vanish (hp'.mul_dvd hd' hgain) ?_
  exact (hv w (fun i => hs (hw' i))).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) _) (by positivity))

end

end Steps.Curve
