import Steps.Harmonic

/-! Counting coprime residues by complete blocks. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


def sift (s n : ℕ) := (range (n+1)).filter (fun j => 0 < j ∧ j.Coprime s)
noncomputable def size (s n : ℕ) : ℝ := (sift s n).card
noncomputable def weightSum (s n : ℕ) : ℝ := ∑ j ∈ sift s n, 1/(j:ℝ)
noncomputable def mean (s n : ℕ) : ℝ := (n:ℝ) * weightSum s n / size s n

lemma in_sift {s n j : ℕ} : j ∈ sift s n ↔ 0 < j ∧ j ≤ n ∧ j.Coprime s := by
  simp only [sift, mem_filter, mem_range, Nat.lt_succ_iff]
  tauto

lemma size_pos {s n : ℕ} (hn : 0 < n) : 0 < size s n := by
  unfold size
  exact_mod_cast Finset.card_pos.mpr (show (sift s n).Nonempty from
    ⟨1,in_sift.mpr ⟨by decide,hn,coprime_one_left _⟩⟩)

lemma mean_self (n : ℕ) : mean n n = rate n := by
  unfold mean size weightSum rate phi units sift
  rw [Finset.mul_sum]
  simp only [← mul_div_assoc, mul_one]

lemma mean_one {n : ℕ} (hn : 0 < n) : mean 1 n = harm n := by
  have hs : sift 1 n = (range n).image (· + 1) := by
    ext j
    rw [in_sift,mem_image]
    constructor
    · rintro ⟨h,h',_⟩
      exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨by omega,mem_range.mp hi,coprime_one_right _⟩
  have hi : Set.InjOn (fun i : ℕ => i+1) (↑(range n)) := by
    intro x _ y _ he
    exact Nat.succ.inj he
  rw [mean,size,weightSum,hs,Finset.card_image_of_injOn hi,card_range,sum_image hi]
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rfl

lemma sift_shift {s u : ℕ} (hd : s ∣ u) (w : ℕ) :
    sift s (u+w) = sift s u ∪ (sift s w).image (u+·) ∧
    Disjoint (sift s u) ((sift s w).image (u+·)) := by
  have he (j : ℕ) : (u+j).Coprime s ↔ j.Coprime s := by
    have hx := (Nat.modEq_zero_iff_dvd.mpr hd).add_right j
    rw [zero_add] at hx
    rw [coprime_iff_gcd_eq_one, coprime_iff_gcd_eq_one, hx.gcd_eq]
  constructor
  · ext j
    rw [in_sift,mem_union,in_sift,mem_image]
    constructor
    · rintro ⟨hp,hn,hc⟩
      by_cases hu : j ≤ u
      · exact .inl ⟨hp,hu,hc⟩
      exact .inr ⟨j-u,in_sift.mpr ⟨by omega, by omega,
        (he _).mp (by rwa [Nat.add_sub_of_le (by omega : u ≤ j)])⟩,by omega⟩
    rintro (⟨h,h',hc⟩ | ⟨i,hi,rfl⟩)
    · exact ⟨h,by omega,hc⟩
    obtain ⟨hp,hb,hc⟩ := in_sift.mp hi
    exact ⟨by omega,by omega,(he i).mpr hc⟩
  apply Finset.disjoint_left.mpr
  intro j hj hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have := (in_sift.mp hi).1
  have := (in_sift.mp hj).2.1
  omega

lemma blocks {s w : ℕ} (hd : s ∣ w) (hw : 0 < w) {p : ℕ} (hp : 1 ≤ p) :
    size s (p*w) = (p:ℝ) * size s w ∧
    weightSum s w + (harm p - 1) * size s w / w ≤ weightSum s (p*w) := by
  induction p, hp using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    obtain ⟨he,hs⟩ := sift_shift (dvd_mul_of_dvd_right hd p) w
    have hi : Set.InjOn (fun j : ℕ => p*w+j) (↑(sift s w)) := by
      intro x _ y _ h
      exact Nat.add_left_cancel h
    rw [Nat.succ_mul,Nat.cast_succ]
    constructor
    · rw [size,he,card_union_of_disjoint hs,Finset.card_image_of_injOn hi,Nat.cast_add]
      change size s (p*w) + size s w = _
      rw [ih.1,add_mul,one_mul]
    have hb : size s w / (((p:ℝ)+1)*w) ≤ ∑ j ∈ sift s w, 1/((p*w+j:ℕ):ℝ) := by
      calc
        _ = ∑ _j ∈ sift s w, 1/(((p:ℝ)+1)*w) := by
          rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,size]
        _ ≤ _ := by
          apply sum_le_sum
          intro j hj
          have h := (in_sift.mp hj).2.1
          apply one_div_le_one_div_of_le (by positivity)
          rw [add_mul,one_mul]
          exact_mod_cast Nat.add_le_add_left h (p*w)
    rw [harm_step,show weightSum s (p*w+w) = weightSum s (p*w) +
      ∑ j ∈ sift s w, 1/((p*w+j:ℕ):ℝ) by rw [weightSum,he,sum_union hs,sum_image hi,weightSum]]
    have ht : ((harm p + 1/((p:ℝ)+1) - 1) * size s w) / w =
        (harm p - 1)*size s w / w + size s w / (((p:ℝ)+1)*w) := by
      field_simp
      ring
    rw [ht,← add_assoc]
    exact add_le_add ih.2 hb

end Steps.Slope
