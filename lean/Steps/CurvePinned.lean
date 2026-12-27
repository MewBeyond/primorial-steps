import Steps.CurveEquipment
import Steps.CurveTallCost
import Steps.CurveShelf

/-! Per-layer selection of the prime scale for arbitrary reduced moduli. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X T U V W M Q N m P L D J : ℕ}
  {A C : ℤ} {F : Frame}

set_option exponentiation.threshold 60000

lemma cap_height (hn : N ≤ m) (hz : b^10 ≤ N*m^29) (ht : top m a b ≤ m*b) :
    top m a b ≤ m^4 := ht.trans ((Nat.mul_le_mul_left _ (step_of hn hz)).trans_eq (by ring))

theorem pinned_layer (h : Points m N a b S t x) (hR : Pin m N P Q b)
    (hE : Equipment L tall N) (htop : m ≤ N^(L+1))
    (hb : 0 < b) (hc : a.Coprime b) (ht : top m a b ≤ m*b)
    (hr : Rate m N) (hg : ∀ i ∈ S, m < t i*N^3)
    (hl : ∀ i ∈ S, m*P < x i*N) (hu : ∀ i ∈ S, x i ≤ m*P) :
    S.card*N ≤ 42*m := by
  have hp := hR.layer
  have hn := hE.large
  have hq := hR.aux
  have hm := hn.trans hR.length
  have hm' := hm.trans (Nat.le_self_pow (by decide : 4 ≠ 0) m)
  have hb' := hR.step.trans (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
  rcases S.eq_empty_or_nonempty with h₀|⟨z,hz⟩
  · simp [h₀]
  let V := N^2*b/(m*P^2)
  have hv (i) (hi : i ∈ S) : t i ≤ V :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (h.shelf (by omega) ht hg hl hi).2
  have hx := (h.shelf (by omega) ht hg hl hz).1
  have hw : V*(m*P^2) ≤ N^2*b := Nat.div_mul_le_self _ _
  refine windows (x:=x) (C:=21) (U:=span P Q N) (K:=N^4*Q)
    (by unfold span;positivity) (by omega) (by positivity) (hR.windows hx) (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (hu _ hi)).trans_eq (by unfold span;ring)
  intro R hsub X hw'
  have hm₂ := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hR.high) (by decide : 2 ≤ 50000)).trans hR.ample
  have hj := (h.sub hsub).grid hc hm₂ hm' (cap_height hR.length hR.limit ht) hw'
    (Nat.zero_le _) (V:=V) (fun i hi => ⟨by simpa using hv _ (hsub hi),Nat.zero_le _⟩)
  exact narrow_grid hj hc (hE.ready hR.length htop hR.ordered) hb' hb hr.charges
    (four_options hr hb hb') (hR.diameter hb hx)
    (tall_volume hE.factor (hR.first hb hx hw))
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((Nat.factorial_le (by decide : 8 ≤ 10)).trans hE.ten))) (hR.second hb hw))

theorem pinned_count (he : Equipment L tall N)
    (hn : 2^580 ≤ N) (hm : N^50000 ≤ m) (hu : m ≤ N^(L+1))
    (hb : 0 < b) (hc : a.Coprime b) (ht : top m a b ≤ m*b)
    (hr : Rate m N) (hz : b^10 ≤ N*m^29) :
    (largeRoots m (m/N) a b).card*N ≤ cost L*m := by
  have hpos := he.high
  have hnm := (Nat.le_self_pow (by decide : 50000 ≠ 0) N).trans hm
  have hm' := hpos.trans_le hnm
  refine apply_sections (by omega) hm' hu hb hc (cap_height hnm hz ht) hr ?_
  intro S t x P hp h hg hl hx
  obtain ⟨Q,hq,h₁,h₂⟩ := choose_root (u:=m^31*P^116) (v:=1) (by decide) (by decide)
    (by exact Nat.succ_le_of_lt (by positivity)) hn
  rw [one_mul] at h₁ h₂
  exact pinned_layer h ⟨hpos,hm,hp,hq,h₁,h₂,hz⟩ he hu hb hc ht hr hg hl hx

end

end Steps.Curve
