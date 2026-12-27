import Steps.CurveCenter
import Steps.CurveGrid

/-! All abscissas on a smooth class agree modulo a unit prime. This removes Q from the effective diameter. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M Q N m P L : ℕ}

set_option exponentiation.threshold 4096

lemma separated_cell {p : ℕ} {r s : ℤ} (hu : (r-s).natAbs ≤ U)
    (hd : U^5 < b*Q^5) (hl : Q ≤ p) (hp : IsCoprime (p:ℤ) (b:ℤ))
    (he : r ≡ s [ZMOD p]) (hn : r ≠ s) : ¬ b ∣ (r-s).natAbs^5 := by
  intro hb
  have hv : p ∣ (r-s).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp he.symm)
  have hc : p.Coprime b := by simpa using Int.isCoprime_iff_nat_coprime.mp hp
  have h₁ := hc.symm.pow_right 5
  have h₂ := h₁.mul_dvd_of_dvd_of_dvd hb (pow_dvd_pow_of_dvd hv 5)
  have h₃ := Nat.le_of_dvd (Nat.pow_pos (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn))) h₂
  exact hd.not_ge (((Nat.mul_le_mul_left b (Nat.pow_le_pow_left hl 5)).trans h₃).trans
    (Nat.pow_le_pow_left hu _))

theorem centered_grid (h : Grid S x t a b X 0 U W M) (hc : a.Coprime b)
    (hm : 253 ≤ M) (hn : 253 ≤ N) (hq : 1 ≤ Q) (ht : b ≤ M) (hb : 0 < b)
    (hd : Charges M N) (hk : 5^b.primeFactors.card ≤ N) (hs : Supply Q N M)
    (hy : ∀ i ∈ S, t i ≤ T+V ∧ T ≤ t i+V)
    (h₀ : U^5 < b*Q^5) (h₁ : Nat.factorial 253*U^3003*V^1045*W^440 < b^1045)
    (h₂ : Nat.factorial 10*U^21*V^4*W^2 < b^4*Q^45) :
    S.card ≤ 21*(N^4*Q) := by
  obtain ⟨u,y,hf,hu,hx,hw,he,rfl,rfl⟩ := h.cast
  have hi : IsCoprime (b:ℤ) (a:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.symm)
  simp only [Nat.cast_zero] at he hf hw
  have ht' (i) (h' : i ∈ S) : |(t i:ℤ)-0-T| ≤ (V:ℤ) := by
    have := hy _ h'
    rw [abs_le]
    omega
  refine count_window (u:=fun i => (x i:ℤ)-X) (y:=fun i => (t i:ℤ)-0)
    (a:=(a:ℤ)) (b:=(b:ℤ)) (X:=(X:ℤ)) ⟨he,?_,?_⟩ hs (by omega)
    (by omega) (by simpa using ht) hn hq hu hf
      (centered_drop hx ht' hw he (by exact_mod_cast h₁))
  · intro w hw'
    exact (mixed_bound hx ht' hw hw').trans_lt (by exact_mod_cast h₂)
  intro R hr p hl hp hc' hf'
  have hh := show Fits R (fun i => (x i:ℤ)-X) (fun i => (t i:ℤ)-0) M from
    ⟨hf.1,fun _ h' => hf.2 _ (hr h')⟩
  suffices hg : ∀ i ∈ R, ∀ l ∈ R, (x i:ℤ)-X ≠ (x l:ℤ)-X →
      ¬ b ∣ (((x i:ℤ)-X)-((x l:ℤ)-X)).natAbs^5 by
    have := separated_flat (j:=5) hb hi hd hk hh (hu.mono (show (R:Set ℕ) ⊆ S from hr))
      hg (fun _ h' => he _ (hr h')) (by decide) hf'
    omega
  intro i hi' l hl'
  apply separated_cell _ h₀ hl hp (hc' _ hi' _ hl')
  change (((x i:ℤ)-X)-((x l:ℤ)-X)).natAbs ≤ U
  obtain ⟨_,_,_,h₃,h₄,_⟩ := h.2.2.2 _ (hr hi')
  obtain ⟨_,_,_,h₅,h₆,_⟩ := h.2.2.2 _ (hr hl')
  omega


end

end Steps.Curve
