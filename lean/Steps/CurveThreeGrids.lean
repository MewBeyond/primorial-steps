import Steps.CurveNarrowGrid

/-! Complementary tests for low and high steps. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M Q N m P L D J : ℕ}
  {A C : ℤ} {F : Frame}

theorem plain_six (h : Grid S x t a b X 0 U W M) (hc : a.Coprime b)
    (hb : 0 < b) (hd : Charges M N) (hk : 4^b.primeFactors.card ≤ N) (hD : 0 < D)
    (hy : ∀ i ∈ S, t i ≤ T+V ∧ T ≤ t i+V)
    (hj : ∀ i ∈ S, |(D:ℤ)*(t i-T:ℤ)+A*(x i-X:ℤ)+C| ≤ (J:ℤ))
    (h₀ : U^4 < b) (h₂ : Nat.factorial 6*U^6*J^2*V < b*D^2) :
    S.card ≤ 21*N := by
  obtain ⟨u,y,hf,hu,hx,_,he,rfl,rfl⟩ := h.cast
  simp only [Nat.cast_zero] at he hf
  have ht' (i) (h' : i ∈ S) : |(t i:ℤ)-0-T| ≤ (V:ℤ) := by
    have := hy _ h'
    rw [abs_le]
    omega
  have hn : 1 ≤ N := (Nat.pow_pos (by decide)).trans_le hk
  refine (count_narrow (j:=2) (u:=fun i => (x i:ℤ)-X) (y:=fun i => (t i:ℤ)-0)
    (X:=(X:ℤ)) (T:=0) hb (grid_coprime hc) hd hk hf hu ?_ he
    (by decide) ?_).trans (by omega)
  · intro i hi l hl hv ht
    exact h₀.not_ge ((Nat.le_of_dvd (Nat.pow_pos (Int.natAbs_pos.mpr (sub_ne_zero.mpr hv)))
      ht).trans (Nat.pow_le_pow_left (grid_span h _ hi _ hl) _))
  unfold ThinFlat
  rw [show 4+2 = (6:ℕ) by decide]
  intro w hw
  have hz := thin_multiple (n:=6) (w:=w) (u:=fun i => (x i:ℤ)-X)
    (y:=fun i => (t i:ℤ)-0) (a:=(a:ℤ)) (b:=(b:ℤ)) (X:=(X:ℤ)) (by decide) he hw
  rw [one_thin] at hz
  have hj' : ∀ i ∈ S,
      |(D:ℤ)*((t i:ℤ)-0-T)+A*((x i:ℤ)-X)+C| ≤ (J:ℤ) :=
    fun i hi => by simpa only [sub_zero] using hj i hi
  have hv : (Nat.factorial 6:ℤ)*(U:ℤ)^6*(J:ℤ)^2*(V:ℤ) < (b:ℤ)*(D:ℤ)^2 :=
    by exact_mod_cast h₂
  have hbound := slope_total (u:=fun i => (x i:ℤ)-X) (y:=fun i => (t i:ℤ)-0) (w:=w)
    (R:=(b:ℤ)) (D:=(D:ℤ)) (A:=A) (C:=C) hx ht' hj' hw (by omega) hv
  have hzero := vanish hz hbound
  exact hzero

theorem shifted_grid (h : Grid S x t a b X 0 U W M) (hc : a.Coprime b)
    (hr : Ready F M Q N) (ht : b ≤ M) (hb : 0 < b)
    (hd : Charges M N) (hk : 5^b.primeFactors.card ≤ N)
    (hy : ∀ i ∈ S, t i ≤ T+V ∧ T ≤ t i+V)
    (h₀ : U^5 < b*Q^5) (h₁ : F.size.factorial*U^F.totalU*V^F.saved*W^(F.totalV-F.saved) < b^F.saved)
    (h₂ : Nat.factorial 10*U^21*V^4*W^2 < b^4*Q^45) :
    S.card ≤ 21*(N^4*Q) := by
  obtain ⟨u,y,hf,hu,hx,hw,he,rfl,rfl⟩ := h.cast
  obtain ⟨hm,hn,hc₀,hq,hs⟩ := hr
  have hi : IsCoprime (b:ℤ) (a:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.symm)
  simp only [Nat.cast_zero] at he hf hw
  have ht' (i) (h' : i ∈ S) : |(t i:ℤ)-0-T| ≤ (V:ℤ) := by
    have := hy _ h'
    rw [abs_le]
    omega
  refine count_frame (F:=F) (u:=fun i => (x i:ℤ)-X) (y:=fun i => (t i:ℤ)-0)
    (b:=(b:ℤ)) (Budget.slice (a:=(a:ℤ)) (X:=(X:ℤ)) ⟨he,?_,?_⟩) hs (by exact_mod_cast hm)
    (by omega) (by simpa using ht) hn hc₀ hq hu hf
      (frame_drop hx ht' hw he (by exact_mod_cast h₁))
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
  exact separated_cell (grid_span h _ (hr hi') _ (hr hl')) h₀ hl hp (hc' _ hi' _ hl')


end

end Steps.Curve
