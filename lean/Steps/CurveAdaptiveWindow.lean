import Steps.CurveAdaptive
import Steps.CurveWide

/-! An enlarged window has few points when every triple is collinear. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma slope_label_budget {D C : ℤ} {K : ℕ} (hm : 0 < m) (hr : Rate m N)
    (hd : 0 < D.natAbs) (hb : 0 < b) (h₀ : D.natAbs ≤ m^4) (h₁ : b ≤ m^4)
    (hp : 0 < K) (hk : ∀ v : ℤ, D*(b:ℤ) ∣ v*C → (K:ℤ) ∣ v) :
    3^K.primeFactors.card ≤ N := by
  have he := Int.natAbs_dvd_natAbs.mpr (hk (D*(b:ℤ)) (dvd_mul_right _ _))
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at he
  have hv : K ≤ (m^4)^4 := by
    refine ((Nat.le_of_dvd (Nat.mul_pos hd hb) he).trans (Nat.mul_le_mul h₀ h₁)).trans ?_
    rw [← pow_two]
    exact Nat.pow_le_pow_right (Nat.pow_pos hm) (by decide)
  exact (Nat.pow_le_pow_left (by decide : 3 ≤ 4) _).trans (price_labels hr hp hv)

lemma adaptive_slope {D A C : ℤ} {r : ℕ} (hm : 0 < m) (hn : 0 < N) (hr : Rate m N)
    (hd : D ≠ 0) (hc : C ≠ 0) (hb : 0 < b) (h₀ : D.natAbs ≤ m^4) (h₁ : b ≤ m^4)
    (h : Points m N a b S t x) (hu : Set.InjOn x (S:Set ℕ))
    (ha : ∀ i ∈ S, D*t i = A+C*x i)
    {k : ℕ} (hmin : ∀ j ∈ S, x i ≤ x j) (hmax : ∀ j ∈ S, x j ≤ x k)
    (hv : ∀ j ∈ S, nearest x i k j ≤ r)
    (hs : C.natAbs*r^3 < N^24*(D.natAbs*b)) :
    S.card ≤ 2*(N^8*N) := by
  obtain ⟨K,hK,hL,hkill⟩ := leading_index (mul_ne_zero hd (by omega : (b:ℤ) ≠ 0)) hc
  have hp := slope_label_budget hm hr (Int.natAbs_pos.mpr hd) hb h₀ h₁ hK hkill
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hL
  refine adaptive_ends hn hmin hmax (fun _ => slope_space hs hL) hv ?_
  intro R hR hg
  exact (sloping_group hK (h.sub hR) (hu.mono (show (R : Set ℕ) ⊆ S from hR))
    (fun _ hi => ha _ (hR hi)) hkill hg).trans hp

lemma adaptive_window (s : Wide m N B) (hh : Height m N B a b)
    (hr : Rate m N) (hc : a.Coprime b) (hb : 0 < b) (hp : 0 < P) (hl : P ≤ B)
    (h : Points m N a b S t x) (g : Tier m N P S t x)
    (hw : Inside S x X (P*N^10)) (ht : Tight m N P a b (P*N^10)) :
    S.card ≤ 2*(N^8*N) := by
  have hu := h.injective s.unit.square hc
  have hm := s.positive
  have hn := s.start
  rcases S.eq_empty_or_nonempty with he|hr'
  · simp [he]
  obtain ⟨i,hi,hmin⟩ := exists_min_image S x hr'
  obtain ⟨k,hk,hmax⟩ := exists_max_image S x hr'
  let d := x k-x i
  let D := (x k:ℤ)-x i
  let A := (x k:ℤ)*t i-x i*t k
  let C := (t k:ℤ)-t i
  have h₄ : N^2 ≤ 2*(N^8*N) := by
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right hn (by decide : 2 ≤ 9)).trans (Nat.le_mul_of_pos_left _ (by decide))
  by_cases h₀ : x k = x i
  · refine (card_le_one.mpr (fun j hj l hl => hu hj hl ?_)).trans ((show 1 ≤ N^2 from Nat.pow_pos hn).trans h₄)
    exact le_antisymm ((hmax j hj).trans (h₀.trans_le (hmin l hl)))
      ((hmax l hl).trans (h₀.trans_le (hmin j hj)))
  have ha (j) (hj : j ∈ S) : D*t j = A+C*x j := by
    have hy := (Nat.add_sub_of_le (hmin j hj)).symm
    have hz := (Nat.add_sub_of_le (hmax j hj)).symm
    exact line_equation hy hz (triple h g hw ht hi hj hk hy hz).1
  have hd : D ≠ 0 := by unfold D;omega
  by_cases hC : C = 0
  · refine (constant_group h hm hn hb hc (hr.tau hb (s.step hh)) (T:=t i) ?_).trans h₄
    intro j hj
    have ht' : D*t j = D*t i := by rw [ha j hj,ha i hi,hC,zero_mul,zero_mul]
    exact_mod_cast mul_left_cancel₀ hd ht'
  obtain ⟨l,hl',hradius⟩ := exists_max_image S (nearest x i k) hr'
  let r := nearest x i k l
  have he : D.natAbs = d := by
    have := hmin k hk
    unfold D d
    omega
  have hd' : 0 < d := he ▸ Int.natAbs_pos.mpr hd
  have hu' : d ≤ m*P := (Nat.sub_le _ _).trans (g _ hk).2.2
  have hU : D.natAbs ≤ m^4 := by
    rw [he]
    have hv : P ≤ m := hl.trans (by simpa using (s.limit (d:=0) (e:=1) (by decide) (by decide)).le)
    exact hu'.trans ((Nat.mul_le_mul_left _ hv).trans (by rw [← sq];exact Nat.pow_le_pow_right hm (by decide)))
  refine adaptive_slope hm hn hr hd hC hb hU (s.step hh) h hu ha hmin hmax hradius ?_
  have hy := (Nat.add_sub_of_le (hmin l hl')).symm
  have hz := (Nat.add_sub_of_le (hmax l hl')).symm
  have hv : t k*r^2 ≤ 2*(m*b) := weighted_triple h g hw ht hi hl' hk hy hz
  have hc' := slope_difference (h _ hi).2.2.2 (h _ hk).2.2.2 (h _ hi).1 (h _ hk).1
    (Nat.add_sub_of_le (hmin k hk)).symm (g _ hk).2.2
  rw [he]
  refine slope_margin s.ten hm hp hb hd' hu' ?_ (g _ hi).2.1.le ?_ hv hc'
  · have := hw _ hi
    have := hw _ hk
    unfold d
    omega
  have := hmax l hl'
  unfold nearest d
  omega

end

end Steps.Curve
