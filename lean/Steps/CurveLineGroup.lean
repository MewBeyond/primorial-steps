import Steps.CurveDenominator
import Steps.BoxSmall

/-! Count horizontal rows by cofactor labels and sloping rows by the leading coefficient. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma constant_group (h : Points m N a b S t x) (hm : 0 < m) (hn : 0 < N)
    (hb : 0 < b) (hc : a.Coprime b) (hd : b.divisors.card ≤ N)
    (hl : ∀ i ∈ S, t i = T) : S.card ≤ N^2 := by
  let f (i : ℕ) := (key a b (t i) (x i),i*N/m)
  let Y := b.divisors ×ˢ range N
  have hmap : Set.MapsTo f (↑S) (↑Y) := by
    intro i hi
    obtain ⟨hi',_,_,_⟩ := h _ hi
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hb.ne'⟩,mem_range.mpr ?_⟩
    exact (Nat.div_lt_iff_lt_mul hm).mpr
      ((Nat.mul_lt_mul_of_pos_right hi' hn).trans_eq (mul_comm m N))
  have hinj : Set.InjOn f (↑S) := by
    intro i hi j hj he
    obtain ⟨_,hti,hx,hi'⟩ := h _ hi
    obtain ⟨_,_,hy,hj'⟩ := h _ hj
    have ht : t i = t j := (hl i hi).trans (hl j hj).symm
    have hk : key a b (t i) (x i) = key a b (t j) (x j) := congrArg Prod.fst he
    rw [← ht] at hj' hk
    exact unique_label hm hb hc hti hi' hj' hx hy hk (congrArg Prod.snd he)
  have hv := card_le_card_of_injOn f hmap hinj
  simp only [Y,card_product,card_range] at hv
  exact hv.trans ((Nat.mul_le_mul_right _ hd).trans_eq (sq N).symm)

lemma sloping_group {D A C : ℤ} {K : ℕ}
    (hb : 0 < K) (h : Points m N a b S t x)
    (hu : Set.InjOn x (S : Set ℕ))
    (ha : ∀ i ∈ S, D*t i = A+C*x i)
    (hk : ∀ v : ℤ, D*(b:ℤ) ∣ v*C → (K:ℤ) ∣ v)
    (hg : ∀ i ∈ S, ∀ j ∈ S, ((x i:ℤ)-x j).natAbs^3 < K) :
    S.card ≤ 3^K.primeFactors.card := by
  let f (k : ℕ) := if k = 0 then -D*a else if k = 2 then A else if k = 3 then C else 0
  have hf (z : ℤ) : valAt 4 f z = z^2*(A+C*z)-D*a := by
    norm_num [valAt,sum_range_succ,f]
    ring
  refine top_labels (u:=fun i => (x i:ℤ)) (n:=3) (f:=f) (D:=D*(b:ℤ)) (by decide) hb ?_ ?_
    (fun i hi j hj hij => hu hi hj (by dsimp at hij;exact_mod_cast hij)) ?_
  · simpa [f] using hk
  · intro i hi
    have hv : (a:ℤ)+i*b = (t i:ℤ)*x i^2 := by exact_mod_cast (h i hi).2.2.2
    rw [hf,← ha _ hi]
    refine ⟨(i:ℤ),?_⟩
    linear_combination -D*hv
  intro i hi j hj hne he
  exact (hg _ hi _ hj).not_ge (Nat.le_of_dvd
    (Nat.pow_pos (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))) he)

end

end Steps.Curve
