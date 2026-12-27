import Steps.CutPrice

/-! The factors introduced by a change of modulus are exactly the primes to remove. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope DirichletCharacter

def extra (q b : ℕ) := b.primeFactors.filter fun p => ¬ p ∣ q

lemma extra_subset (q b : ℕ) : extra q b ⊆ b.primeFactors := filter_subset _ _

lemma extra_coprime (q b : ℕ) : q.Coprime (radicalOf (extra q b)) := by
  apply Nat.Coprime.prod_right
  intro p hp
  exact ((Nat.prime_of_mem_primeFactors ((extra_subset q b) hp)).coprime_iff_not_dvd.mpr
    (mem_filter.mp hp).2).symm

lemma radical_divides (q b : ℕ) : radicalOf (extra q b) ∣ b := by
  exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun i => i) (extra_subset q b))
    (Nat.prod_primeFactors_dvd b)

lemma masked_truncation {q b : ℕ} (hb : 0 < b) (χ : DirichletCharacter ℂ q) (s : ℂ) :
    masked χ s (extra q b) b = truncation χ b s := by
  let T := Ico 1 (b+1)
  have hu : units b = T.filter (fun i => i.Coprime b) := by
    ext i
    simp only [T,mem_units,mem_filter,mem_Ico,Nat.lt_succ_iff,and_assoc]
    rfl
  rw [truncation,hu,sum_filter,masked,total]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases hi : i.Coprime b
  · have hn : ∀ p ∈ extra q b, ¬ p ∣ i := by
      intro p hp hd
      obtain ⟨h,hb,_⟩ := Nat.mem_primeFactors.mp (extra_subset q b hp)
      exact (Nat.not_coprime_of_dvd_of_dvd h.one_lt hd hb) hi
    rw [maskValue,if_pos hn,if_pos hi]
  rw [if_neg hi,maskValue]
  split
  next hh =>
      have he : ¬ i.Coprime q := by
        intro hc
        apply hi
        apply Nat.coprime_of_dvd
        intro p hp hd hdb
        have hn : ¬ p ∣ q := fun hv =>
          (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd hv) hc
        exact hh p (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hdb,hb.ne'⟩,hn⟩) hd
      rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime i q).mp he),zero_mul]
  · rw [zero_mul]

theorem varying_nonzero {q N : ℕ} [NeZero q] {s : ℂ} (hl : 0 < s.re) (hr : s.re < 1)
    (hN : LargeEnough s N) (hq : ∀ p : ℕ, p.Prime → ¬ p ∣ q → N ≤ p)
    {χ : DirichletCharacter ℂ q} (hp : Prepared χ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ b : ℕ, 0 < b → q ∣ b → Enough b B → truncation χ b s ≠ 0 := by
  obtain ⟨B,hB,h⟩ := masked_nonzero hl hr hN hp
  refine ⟨B,hB,fun b hb hd he => ?_⟩
  have hs : NewFactors q N (extra q b) := by
    intro p hpb
    have hv := Nat.prime_of_mem_primeFactors (extra_subset q b hpb)
    have hn := (mem_filter.mp hpb).2
    exact ⟨hv,hn,hq p hv hn⟩
  obtain ⟨X,hX⟩ := radical_divides q b
  have ht : q ∣ X := (extra_coprime q b).dvd_of_dvd_mul_left (hX ▸ hd)
  have hv := h _ hs X ht (price_bound hb (zero_le_one.trans hB) he
    (extra_subset q b) hX.symm)
  rw [← hX,masked_truncation hb] at hv
  exact hv

end

end Steps.Inverse
