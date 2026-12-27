import Steps.CharacterTest

/-! Adding one excluded prime to a complete-period sum. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open DirichletCharacter Steps.Slope

def maskValue (S : Finset ℕ) (u : ℕ → ℂ) (i : ℕ) : ℂ :=
  if ∀ p ∈ S, ¬ p ∣ i then u i else 0

lemma mask_empty (u : ℕ → ℂ) : maskValue ∅ u = u := by
  ext
  simp [maskValue]

lemma mask_insert (S : Finset ℕ) (u : ℕ → ℂ) (p i : ℕ) :
    maskValue (insert p S) u i = maskValue S u i -
      (if p ∣ i then maskValue S u i else 0) := by
  by_cases h : p ∣ i <;> simp [maskValue,h]

lemma mult_range {p : ℕ} (hp : 0 < p) (Y : ℕ) :
    (Ico 1 (p*Y+1)).filter (fun i => p ∣ i) = (Ico 1 (Y+1)).image (p*·) := by
  ext i
  simp only [mem_filter,mem_Ico,mem_image,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨hi,hy⟩,j,rfl⟩
    exact ⟨j,⟨by by_contra! h; simp [show j = 0 by omega] at hi,
      (Nat.mul_le_mul_left_iff hp).mp hy⟩,rfl⟩
  · rintro ⟨j,⟨hj,hy⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hp hj,Nat.mul_le_mul_left p hy⟩,dvd_mul_right p j⟩

lemma sum_delete_prime (u : ℕ → ℂ) {p : ℕ} (hp : 0 < p) (Y : ℕ) :
    (∑ i ∈ Ico 1 (p*Y+1), if p ∣ i then 0 else u i) =
    (∑ i ∈ Ico 1 (p*Y+1), u i) - (∑ i ∈ Ico 1 (Y+1), u (p*i)) := by
  have hi : ∀ a ∈ Ico 1 (Y+1), ∀ b ∈ Ico 1 (Y+1), p*a = p*b → a = b :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he
  rw [← sum_image hi,← mult_range hp, sum_filter, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : p ∣ i <;> simp [h]

variable {q : ℕ} (χ : DirichletCharacter ℂ q)

lemma mask_mul {S : Finset ℕ} (hS : ∀ v ∈ S, Nat.Prime v) {p : ℕ} (hp : p.Prime)
    (hn : p ∉ S) (i : ℕ) :
    maskValue S (fun a => χ a) (p*i) = χ p * maskValue S (fun a => χ a) i := by
  have he : (∀ v ∈ S, ¬ v ∣ p*i) ↔ ∀ v ∈ S, ¬ v ∣ i := by
    refine ⟨fun h v hv hd => h v hv (dvd_mul_of_dvd_right hd p),fun h v hv hd => ?_⟩
    have he := ((hS v hv).dvd_mul.mp hd).resolve_right (h v hv)
    exact hn (((Nat.prime_dvd_prime_iff_eq (hS v hv) hp).mp he) ▸ hv)
  rw [maskValue,maskValue,if_congr he rfl rfl,Nat.cast_mul,map_mul]
  split <;> simp

def masked (s : ℂ) (S : Finset ℕ) := total (maskValue S (fun a => χ a)) s

def atom (s : ℂ) (p : ℕ) := χ p * (p:ℂ)^(-s)

lemma masked_step (s : ℂ) {S : Finset ℕ} (hS : ∀ v ∈ S, Nat.Prime v) {p : ℕ}
    (hp : p.Prime) (hn : p ∉ S) (Y : ℕ) :
    masked χ s (insert p S) (p*Y) =
      masked χ s S (p*Y) - atom χ s p * masked χ s S Y := by
  let u := fun i : ℕ => maskValue S (fun a => χ a) i * (i:ℂ)^(-s)
  calc
    _ = ∑ i ∈ Ico 1 (p*Y+1), if p ∣ i then 0 else u i := by
      unfold masked total
      exact sum_congr rfl fun i _ => by
        rw [mask_insert]
        by_cases h : p ∣ i <;> simp [h,u]
    _ = _ := by
      rw [sum_delete_prime u hp.pos]
      unfold masked total
      rw [mul_sum]
      refine congrArg (fun z => (∑ i ∈ Ico 1 (p*Y+1), u i) - z)
        (sum_congr rfl (fun i _ => ?_))
      simp only [u,mask_mul χ hS hp hn,nat_mul_cpow,atom]
      ring

end

end Steps.Inverse
