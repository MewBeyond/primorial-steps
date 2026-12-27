import Steps.CurveGain
import Steps.CurveResidues
import Steps.CurvePrimes

/-! Covering by residues, with a common budget for every subset. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S T : Finset ι} {u y : ι → ℤ} {a b X : ℤ} {g : ℕ → ℤ → ℤ}
  {M N Q p n j e k : ℕ}

lemma by_cover {α : Type} (A : Finset α) (f : α → ι → Prop)
    (hc : ∀ i ∈ S, ∃ z ∈ A, f z i)
    (ht : ∀ T ⊆ S, T.Nonempty → ∀ z ∈ A, (∀ i ∈ T, f z i) → T.card ≤ k) :
    S.card ≤ A.card*k := by
  let F (z : α) := S.filter (f z)
  have hs : S ⊆ A.biUnion F := by
    intro i hi
    obtain ⟨z,hz,hf⟩ := hc i hi
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hi,hf⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le_card_mul A F k ?_)
  intro z hz
  rcases (F z).eq_empty_or_nonempty with he|h
  · simp [he]
  exact ht _ (filter_subset _ _) h z hz (fun _ hi => (mem_filter.mp hi).2)

lemma by_degree (v : ι → ℤ) (q : ℤ)
    (h : (S.image fun i => v i % q).card ≤ n)
    (ht : ∀ T ⊆ S, ∀ j ∈ T, (∀ i ∈ T, v i ≡ v j [ZMOD q]) → T.card ≤ k) :
    S.card ≤ n*k := by
  refine le_trans (by_cover (S.image fun i => v i % q)
    (fun z i => v i % q = z) ?_ ?_) (Nat.mul_le_mul_right _ h)
  · exact fun i hi => ⟨_,mem_image_of_mem _ hi,rfl⟩
  rintro T hs ⟨j,hj⟩ z _ he
  exact ht T hs j hj (fun i hi => (he i hi).trans (he j hj).symm)

lemma by_residue (v : ι → ℤ) (hp : 0 < p)
    (ht : ∀ T ⊆ S, ∀ j ∈ T, (∀ i ∈ T, v i ≡ v j [ZMOD p]) → T.card ≤ k) :
    S.card ≤ p*k := by
  refine by_degree v p ?_ ht
  have h : 0 < (p:ℤ) := by exact_mod_cast hp
  have hs : (S.image fun i => v i % (p:ℤ)) ⊆ Ico (0:ℤ) p := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩
  simpa using card_le_card hs

lemma invertible (hp : p.Prime) {z : ℤ} (h : ¬ (p:ℤ) ∣ z) : IsCoprime (p:ℤ) z := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  rw [Int.natAbs_natCast,hp.coprime_iff_not_dvd]
  exact fun he => h (Int.natAbs_dvd_natAbs.mp (by simpa using he))

def Budget (S : Finset ι) (u y : ι → ℤ) (a b X : ℤ) (Q N : ℕ) :=
  (∀ i ∈ S, equation a b X 0 (u i) (y i)) ∧
  (∀ w : Fin 10 → ι, (∀ i, w i ∈ S) → |(table u y w).det| < b^4*(Q:ℤ)^45) ∧
  (∀ T ⊆ S, ∀ p : ℕ, Q ≤ p → IsCoprime (p:ℤ) b →
    (∀ i ∈ T, ∀ j ∈ T, u i ≡ u j [ZMOD p]) → Flat 10 T u y → T.card ≤ 21*N)

lemma Budget.down (h : Budget S u y a b X Q N) (ht : T ⊆ S) : Budget T u y a b X Q N :=
  ⟨fun _ hi => h.1 _ (ht hi),fun _ hw => h.2.1 _ (fun i => ht (hw i)),
    fun _ hr => h.2.2 _ (hr.trans ht)⟩


/-- Local guarantee used after selecting a smooth residue pair. -/
def Slice (S : Finset ι) (u y : ι → ℤ) (b : ℤ) (Q N : ℕ) :=
  ∀ T ⊆ S, ∀ p : ℕ, Q ≤ p → IsCoprime (p:ℤ) b →
    (∀ i ∈ T, ∀ j ∈ T, u i ≡ u j [ZMOD (p:ℤ)]) →
    ∀ n : ℕ, ∀ g : ℕ → ℤ → ℤ, Family (n+1) g →
    (∀ i ∈ T, form (n+1) g (u i) (y i) = 0) →
    ∀ x t : ℤ, (∀ i ∈ T, u i ≡ x [ZMOD (p:ℤ)]) → (∀ i ∈ T, y i ≡ t [ZMOD (p:ℤ)]) →
    IsCoprime (p:ℤ) (form n (diff g) x t) → T.card ≤ 21*N

lemma Slice.down (h : Slice S u y b Q N) (ht : T ⊆ S) : Slice T u y b Q N :=
  fun _ hr => h _ (hr.trans ht)

lemma Budget.slice (h : Budget S u y a b X Q N) : Slice S u y b Q N := by
  intro T ht p hl hp hv n g hf he x t hu hy hc
  refine h.2.2 T ht p hl hp hv
    (flat_on_class hf he hu hy hc hp (fun _ hi => h.1 _ (ht hi)) ?_)
  intro w hw
  exact (h.2.1 _ (fun j => ht (hw j))).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) _) (by positivity))

end

end Steps.Curve
