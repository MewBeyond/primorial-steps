import Steps.SplitSupply

/-! Exponential gain with an integer height bound. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial
open Filter

def Prepared (f : ℤ[X]) (k : ℕ) : Prop :=
  f.eval 0 = 1 ∧ Supply f k ∧ ∃ e : ℕ, ∀ᶠ b in atTop, Regular f e b

def Values (F : ℤ[X]) (k : ℕ) (cond : ℕ → Prop) : Prop :=
  ∃ B C : ℕ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ x D : ℕ,
    Span n B x ∧ cond x ∧ F.eval (x:ℤ) ≠ 0 ∧ Root F (D^k) x ∧ 2^n*x ≤ C*D^k

theorem normal_gain {k : ℕ} {f : ℤ[X]} (hk : 2 ≤ k) (hf : Prepared f k) :
    Values f k (fun _ => True) := by
  obtain ⟨hc,⟨A,hs⟩,e,hr⟩ := hf
  obtain ⟨m,hm⟩ := eventually_atTop.1 hr
  refine ⟨(1+A*6*k)*(e*k+1),8,by positivity,?_⟩
  filter_upwards [hs,eventually_ge_atTop m,eventually_ge_atTop 2] with n h hm' hn
  obtain ⟨s,h₀,h₁⟩ := h
  obtain ⟨hb,hg⟩ := bounds h₀ h₁
  let q := ∏ p ∈ s,p
  have h₂ : 2^n ≤ q := (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 6*n)).trans hb.1
  have h₃ : n < q^k := hb.big.trans_le (Nat.le_pow (by omega))
  obtain ⟨x,D,hx,hu,hd,ht⟩ := finite_gain hk hc (fun p hp => (h₁ p hp).1) rfl hg
    (show 1 < 2^n from Nat.one_lt_two_pow (by omega)) h₂ (by rw [h₀];exact six (by omega))
    (fun b h' _ => hm b ((hm'.trans h₃.le).trans h'))
  have hv := hb.sample hn (by omega : 0 < k) hx hu
  refine ⟨x,D,hv,trivial,?_,hd,ht.le⟩
  obtain ⟨w,hw,_,he,_⟩ := hm x (hm'.trans hv.big.le)
  rw [he]
  exact Int.ofNat_ne_zero.mpr (show w ≠ 0 from (lt_of_le_of_lt (Nat.zero_le n) (hv.big.trans_le hw)).ne')

end Steps.Grid
