import Steps.CurveLayerWindow
import Steps.BoxModulus

/-! A uniform large-square estimate up to the fifth-power threshold. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 60000

theorem broad_layer (s : Broad m N B) (hh : Height m N B a b) (he : Equipment L angled N) (hn : 2^38 ≤ N)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hu : m ≤ N^(L+1)) : S.card*N ≤ 42*m := by
  rcases le_or_gt b ((P*N^2)^3) with h₀|h₀
  · exact (grouped s hh hr hc hb hp hl h g h₀).trans (Nat.mul_le_mul_right _ (by decide))
  rcases le_or_gt (N^20*b) (m*P) with hd|hd
  · exact (line_range s hh hr hc hb hp h g hd h₀).trans (Nat.mul_le_mul_right _ (by decide))
  rcases le_total (b^25) (m^48) with h₂|h₂
  · rcases le_total (b^5) (m^6) with h₁|h₁
    · have ha : b^5 ≤ m^6*1^38 := by simpa using h₁
      refine window_partition s g hp (by decide : 0 < 1) (by simpa using s.positive) ?_
      intro R hR X hw j hj
      exact middle_window s hh he hr hc hb hp hl (h.sub hR) (g.sub hR) hu hd
        (by decide : 0 < 1) (by simpa using s.positive) h₂ ha (.inl ⟨rfl,h₁⟩) hw hj
    obtain ⟨Q,hQ⟩ := medium_choice s h₁ h₂ hn
    have hq := s.start.trans_le hQ.lower
    have hat := hQ.roof s
    refine window_partition s g hp hq ((Nat.pow_le_pow_right hq (by decide : 8 ≤ 10)).trans hat) ?_
    intro R hR X hw j hj
    exact middle_window s hh he hr hc hb hp hl (h.sub hR) (g.sub hR) hu hd hq
      hat hQ.cap hQ.reach (.inr hQ) hw hj
  obtain ⟨Q,hq,hQ⟩ := peak_choice s h₂ hn
  refine window_partition s g hp (s.start.trans_le hq) (hQ.roof s) ?_
  intro R hR X hw j hj
  exact peak_window s hh he hr hc hb hp hl (h.sub hR) (g.sub hR) hu hQ hq hw hj

theorem broad_count (he : Equipment L angled N) (hn : 2^38 ≤ N) (hm : N^50000 ≤ m) (hu : m ≤ N^(L+1))
    (hb : 0 < b) (hc : a.Coprime b) (hr : Rate m N) (hh : N^5000*(top m a b)^5 ≤ m^19) :
    top m a b ≤ m^4 ∧ (largeRoots m (m/N) a b).card*N ≤ cost L*m := by
  obtain ⟨B,s,he'⟩ := broad_envelope he.ten hm hh
  have ht : Height m N B a b := he'
  have hx := s.height ht
  refine ⟨hx,apply_sections s.start (le_trans (by decide) s.long) hu hb hc hx hr ?_⟩
  intro S t x P hP hz hg hl hx'
  rcases S.eq_empty_or_nonempty with hr'|⟨i,hi⟩
  · simp [hr']
  have g : Tier m N P S t x := fun j hj => ⟨hg _ hj,hl _ hj,hx' _ hj⟩
  exact broad_layer s ht he hn hr hc hb hP (s.bounds hz ht g hi).2 hz g hu

end

end Steps.Curve
