import Steps.ComparisonWindows

/-! A reduced representative puts the upper bound exactly at bm/j.
    Interpolating the length adds at most one prime in each component. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

noncomputable def theta (b r j m : ℕ) := mass (primes b r j (b*m/j))
noncomputable def smoothCut (b j : ℕ) (x : ℝ) := ⌊(b:ℝ)*x/j⌋₊

lemma class_edges {b r j m : ℕ} (hr : r ∈ units b) (hj : 0 < j) (hm : 0 < m) :
    primes b r j (top m r b / j) = primes b r j (b*m/j) := by
  obtain ⟨hr,hr',_⟩ := mem_units.mp hr
  have hx : b*m = (m-1)*b + b := by
    rw [mul_comm b,← Nat.succ_mul,show (m-1).succ = m by omega]
  have hy : top m r b ≡ r [MOD b] := by
    simpa [top] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left b (m-1))).add_left r
  ext p
  rw [mem_primes,mem_primes,Nat.le_div_iff_mul_le hj,Nat.le_div_iff_mul_le hj,mul_comm p]
  constructor
  · exact fun ⟨h,h₁,h₂⟩ => ⟨h,h₁.trans (by unfold top;omega),h₂⟩
  exact fun ⟨h,h₁,h₂⟩ => ⟨h,(h₂.trans hy.symm).le_of_lt_add (by unfold top;omega),h₂⟩

theorem split_log {b r m : ℕ} (hr : r ∈ units b) (hm : 0 < m) :
    Real.log (cost m r b : ℝ) = ∑ j ∈ units b, theta b r j m := by
  rw [log_cost (mem_units.mp hr).2.2]
  apply sum_congr rfl
  intro j hj
  rw [class_edges hr (mem_units.mp hj).1 hm,theta]

lemma in_cut {b j p : ℕ} {x : ℝ} (hj : 0 < j) (hx : 1 ≤ x) :
    p ≤ smoothCut b j x ↔ ((j*p:ℕ):ℝ) ≤ (b:ℝ)*x := by
  rw [smoothCut,Nat.le_floor_iff (by positivity),le_div_iff₀ (by positivity),
    Nat.cast_mul,mul_comm (j:ℝ)]

lemma cut_inclusion {b r j : ℕ} {x : ℝ} (hj : 0 < j) (hx : 1 ≤ x) :
    primes b r j (b*⌊x⌋₊/j) ⊆ primes b r j (smoothCut b j x) := by
  intro p hp
  obtain ⟨hh,hu,he⟩ := mem_primes.mp hp
  refine mem_primes.mpr ⟨hh,(in_cut hj hx).mpr ?_,he⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : 0 ≤ x))
    (Nat.cast_nonneg b))
  exact_mod_cast (show j*p ≤ b*⌊x⌋₊ from (mul_comm _ _).le.trans
    ((Nat.le_div_iff_mul_le hj).mp hu))

lemma cut_count {b r j : ℕ} {x : ℝ} (hb : 0 < b) (hj : 0 < j) (hx : 1 ≤ x) :
    (primes b r j (smoothCut b j x) \ primes b r j (b*⌊x⌋₊/j)).card ≤ 1 := by
  have sub (p : ℕ) (hp : p ∈ primes b r j (smoothCut b j x) \ primes b r j (b*⌊x⌋₊/j)) :
      b*⌊x⌋₊ < j*p ∧ j*p < b*⌊x⌋₊+b ∧ j*p ≡ r [MOD b] := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hu,he⟩ := mem_primes.mp hu
    refine ⟨lt_of_not_ge (fun h => hn (mem_primes.mpr ⟨hp',
      (Nat.le_div_iff_mul_le hj).mpr (by rwa [mul_comm]),he⟩)),?_,he⟩
    have hh := ((in_cut hj hx).mp hu).trans_lt
      (mul_lt_mul_of_pos_left (Nat.lt_floor_add_one x) (show (0:ℝ) < b by positivity))
    rw [mul_add,mul_one] at hh
    exact_mod_cast hh
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp₁,hp₂,hp₃⟩ := sub p hp
  obtain ⟨hq₁,hq₂,hq₃⟩ := sub q hq
  have he := hp₃.trans hq₃.symm
  exact Nat.eq_of_mul_eq_mul_left hj (le_antisymm
    (he.le_of_lt_add (by omega)) (he.symm.le_of_lt_add (by omega)))

end Steps.Slope.Race
