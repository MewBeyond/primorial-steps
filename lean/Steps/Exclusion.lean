import Steps.ResidueBlocks

/-! Removing one new prime from the harmonic sum. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


lemma sift_exclude {s p : ℕ} (hp : p.Prime) (hc : p.Coprime s) (w : ℕ) :
    sift s (p*w) = sift (s*p) (p*w) ∪ (sift s w).image (p*·) ∧
    Disjoint (sift (s*p) (p*w)) ((sift s w).image (p*·)) := by
  have he (i : ℕ) : i.Coprime p ↔ ¬ p ∣ i := by
    rw [coprime_comm,hp.coprime_iff_not_dvd]
  constructor
  · ext j
    rw [in_sift,mem_union,in_sift,mem_image,coprime_mul_iff_right,he]
    constructor
    · rintro ⟨h,h',hs⟩
      by_cases hd : p ∣ j
      · obtain ⟨i,rfl⟩ := hd
        exact .inr ⟨i,in_sift.mpr ⟨Nat.pos_of_mul_pos_left h,
          Nat.le_of_mul_le_mul_left h' hp.pos,(coprime_mul_iff_left.mp hs).2⟩,rfl⟩
      exact .inl ⟨h,h',hs,hd⟩
    rintro (⟨h,h',hs,_⟩ | ⟨i,hi,rfl⟩)
    · exact ⟨h,h',hs⟩
    obtain ⟨h,h',hs⟩ := in_sift.mp hi
    exact ⟨Nat.mul_pos hp.pos h,Nat.mul_le_mul_left p h',coprime_mul_iff_left.mpr ⟨hc,hs⟩⟩
  exact Finset.disjoint_left.mpr fun j hj hz => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (he _).mp (coprime_mul_iff_right.mp (in_sift.mp hj).2.2).2 (dvd_mul_right p i)

lemma exclude_values {s p : ℕ} (hp : p.Prime) (hc : p.Coprime s) (w : ℕ) :
    size (s*p) (p*w) = size s (p*w) - size s w ∧
    weightSum (s*p) (p*w) = weightSum s (p*w) - weightSum s w / p := by
  obtain ⟨he,hd⟩ := sift_exclude hp hc w
  have hi : Set.InjOn (fun i : ℕ => p*i) ↑(sift s w) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  constructor
  · rw [size,size,he,card_union_of_disjoint hd,Finset.card_image_of_injOn hi,
      Nat.cast_add,size,add_sub_cancel_right]
  rw [weightSum,weightSum,he,sum_union hd,sum_image hi,weightSum,
    div_eq_mul_inv (∑ j ∈ sift s w, 1/(j:ℝ)),Finset.sum_mul]
  have ht : ∑ i ∈ sift s w, 1/((p*i:ℕ):ℝ) = ∑ i ∈ sift s w, (1/(i:ℝ))*(p:ℝ)⁻¹ := by
    apply sum_congr rfl
    intro i _
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,one_mul]
  rw [ht,add_sub_cancel_right]

lemma increment {s p w : ℕ} (hp : p.Prime) (hc : p.Coprime s)
    (hw : 0 < w) (hd : s ∣ w) :
    mean (s*p) (p*w) = mean s (p*w) + (mean s (p*w) - mean s w)/(p-1 : ℝ) ∧
    mean s (p*w) + avg p ≤ mean (s*p) (p*w) := by
  obtain ⟨hsize,hsum⟩ := blocks hd hw (show 1 ≤ p from hp.pos)
  obtain ⟨he,hr⟩ := exclude_values hp hc w
  have hs : 0 < size s w := size_pos hw
  have ht := sub_pos.mpr (two_cast hp.two_le)
  have hu : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hmain : mean (s*p) (p*w) = mean s (p*w) +
      (mean s (p*w) - mean s w)/(p-1 : ℝ) := by
    unfold mean
    rw [he,hr,hsize,Nat.cast_mul,← sub_one_mul]
    field_simp
    ring
  refine ⟨hmain,?_⟩
  rw [hmain,avg]
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ ht.le
  unfold mean
  rw [hsize,Nat.cast_mul,mul_assoc,mul_div_mul_left _ _ hu.ne',← sub_div,
    le_div_iff₀ hs]
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity : (0:ℝ) < w)] at hsum
  linarith only [hsum]

end Steps.Slope
