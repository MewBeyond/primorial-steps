import Steps.ClassCost
import Steps.Upstream

/-! Logarithmic comparison of the prime classes of a moving interval. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical

noncomputable def mass (s : Finset ℕ) := ∑ p ∈ s, Real.log (p : ℝ)
noncomputable def phi (b : ℕ) : ℝ := ((units b).card : ℝ)
noncomputable def rate (b : ℕ) : ℝ := (∑ j ∈ units b, ((b : ℝ) / j)) / phi b

lemma phi_pos {b : ℕ} (hb : 0 < b) : 0 < phi b := by
  unfold phi
  exact_mod_cast Finset.card_pos.mpr (show (units b).Nonempty from ⟨1,one_unit hb⟩)

lemma rate_pos {b : ℕ} (hb : 0 < b) : 0 < rate b := by
  refine div_pos (Finset.sum_pos (fun j hj => ?_) ⟨1,one_unit hb⟩) (phi_pos hb)
  have := (mem_units.mp hj).1
  positivity

lemma mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h fun p _ _ => Real.log_natCast_nonneg p

lemma mass_product {s : Finset ℕ} (h : ∀ p ∈ s, 0 < p) :
    Real.log ((∏ p ∈ s,p : ℕ) : ℝ) = mass s := by
  rw [Nat.cast_prod]
  exact Real.log_prod s _ (fun p hp => by exact_mod_cast (h p hp).ne')

lemma class_sum {a b : ℕ} (ha : a.Coprime b) (x : ℕ → ℕ) :
    mass ((units b).biUnion (fun j => primes b a j (x j))) =
      ∑ j ∈ units b, mass (primes b a j (x j)) :=
  sum_biUnion (disjoint_classes ha fun j => through (x j))

lemma log_cost {m a b : ℕ} (ha : a.Coprime b) :
    Real.log (cost m a b : ℝ) = ∑ j ∈ units b, mass (primes b a j (top m a b / j)) :=
  (mass_product (fun _ h => (mem_pool.mp h).1.pos)).trans (class_sum ha _)

lemma parts_bound {a b M : ℕ} (ha : a.Coprime b) (hM : 0 < M) :
    (∑ j ∈ units b, mass (part b a j M.primeFactors)) ≤ Real.log (M : ℝ) := by
  let P := M.primeFactors
  have h : (units b).biUnion (fun j => part b a j P) ⊆ P := by
    intro p hp
    obtain ⟨_,_,ht⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp ht).1
  have hrad : rad M ∣ M := prod_primes_dvd _ (fun _ hp => (prime_of_mem_primeFactors hp).prime)
    (fun _ hp => dvd_of_mem_primeFactors hp)
  have hp : 0 < (rad M : ℝ) := by exact_mod_cast rad_pos M
  have hu : (rad M : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hrad
  refine le_trans ?_ (Real.log_le_log hp hu)
  have he : Real.log (rad M : ℝ) = mass P :=
    mass_product fun _ h => (prime_of_mem_primeFactors h).pos
  rw [he]
  have hv := mass_mono h
  unfold mass at *
  rw [sum_biUnion (disjoint_classes ha fun _ => P)] at hv
  exact hv

def endPoint (m a b j : ℕ) := top m a b / j
def edge (m a j : ℕ) := max m (a/j)

lemma moving_class {m a b M j : ℕ} (hm : 0 < m) (hb : 0 < b)
    (ha : a.Coprime b) (hj : j ∈ units b) (hM : 0 < M) (hd : ∀ i < m, a+i*b ∣ M) :
    mass (primes b a j (endPoint m a b j)) + mass (primes b a j m) ≤
      mass (part b a j M.primeFactors) + mass (primes b a j (edge m a j)) := by
  let A := primes b a j (endPoint m a b j)
  let B := primes b a j m
  let C := part b a j M.primeFactors
  let D := primes b a j (edge m a j)
  have hj' := (mem_units.mp hj).1
  have h₁ : B ⊆ C ∩ D := by
    intro p hp
    obtain ⟨hp,hl,he⟩ := mem_primes.mp hp
    obtain ⟨i,hi,hu⟩ := slot hp.pos (pair_coprime ha he).2 a
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,dvd_trans hu (hd i (hi.trans_le hl)),hM.ne'⟩,he⟩,
      mem_primes.mpr ⟨hp,hl.trans (le_max_left _ _),he⟩⟩
  have h₂ : A ⊆ C ∪ D := by
    intro p hp
    obtain ⟨hp,hl,he⟩ := mem_primes.mp hp
    apply mem_union.mpr
    by_cases hx : a ≤ j*p
    · have ht : j*p ≤ top m a b := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hj').mp hl
      obtain ⟨i,hi,hu⟩ := hit hm hb ha he ht hp (.inr hx)
      exact .inl (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp,dvd_trans hu (hd i hi),hM.ne'⟩,he⟩)
    have h : p ≤ a/j := (Nat.le_div_iff_mul_le hj').mpr (by rw [mul_comm]; omega)
    exact .inr (mem_primes.mpr ⟨hp,h.trans (le_max_right _ _),he⟩)
  have hu : A ∪ B ⊆ C ∪ D := union_subset h₂ (h₁.trans (inter_subset_left.trans subset_union_left))
  have hv : A ∩ B ⊆ C ∩ D := inter_subset_right.trans h₁
  have h := add_le_add (mass_mono hu) (mass_mono hv)
  unfold mass at *
  rwa [sum_union_inter, sum_union_inter] at h

end Steps.Slope
