import Steps.Prepare

/-! Gain over the size of the argument in any prescribed progression. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial
open Filter

lemma Span.resize {n B x A y d : ℕ} (h : Span n B x) (hn : 0 < n) (ha : A ≤ n)
    (hl : x ≤ y) (hu : y ≤ A*x^d) : Span n (1+B*d) y := by
  refine ⟨h.1.trans hl,hu.trans ?_⟩
  refine (Nat.mul_le_mul (ha.trans (Nat.le_pow hn)) (Nat.pow_le_pow_left h.2 d)).trans_eq ?_
  rw [← pow_mul,← pow_add]
  congr 1
  ring

theorem large_values {F : ℤ[X]} {k m : ℕ} (a : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (hd : 2 ≤ F.natDegree) (hf : Reduced F) (hp : PrimeInput F) :
    Values F k (fun x => x ≡ a [MOD m]) := by
  obtain ⟨c,M,hc,hM,hm',hz,f,ht,he⟩ := prepare a hk hm hd hf hp
  obtain ⟨B,L,_,hs⟩ := normal_gain hk ht
  refine ⟨1+B*1,(c+M)*L,by positivity,?_⟩
  filter_upwards [hs,eventually_ge_atTop (c+M)] with n h hn
  obtain ⟨x,D,hx,_,hv,hr,hg⟩ := h
  have h₁ := hx.big
  have h₂ : x ≤ c+M*x := by nlinarith
  have h₃ : c+M*x ≤ (c+M)*x := by nlinarith
  refine ⟨c+M*x,D,hx.resize (by omega) hn h₂ (by rwa [pow_one]),?_,?_,?_,?_⟩
  · apply Nat.ModEq.trans _ hc
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hm' x)).add_left c
  · rw [he]
    exact mul_ne_zero hz hv
  · rw [root_iff,he]
    exact dvd_mul_of_dvd_right ((root_iff ..).mp hr) _
  calc
    2^n*(c+M*x) ≤ 2^n*((c+M)*x) := Nat.mul_le_mul_left _ h₃
    _ = (c+M)*(2^n*x) := by ring
    _ ≤ (c+M)*(L*D^k) := Nat.mul_le_mul_left _ hg
    _ = _ := by ring

end Steps.Grid
