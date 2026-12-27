import Steps.ShortRates

/-! The initial modulus checks use only integer primality tests and rational sums. -/

namespace Steps.Slope

open Nat Finset
open scoped Classical


set_option maxHeartbeats 4900000
set_option maxRecDepth 4096

lemma below_sixteen {b : ℕ} (hb : 2 ≤ b) (hu : b < 16) (hn : ¬ b.Prime) :
    Beaten b := by
  have he : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hn (by decide +kernel))
  · exact False.elim (hn (by decide +kernel))
  · refine ⟨5,by decide +kernel,by decide,?_⟩
    have hu₁ : units 4 = {1,3} := by decide +kernel
    rw [prime_formula (by decide +kernel : Nat.Prime 5),rate,phi,hu₁]
    norm_num [avg,harm,Finset.sum_range_succ,Finset.sum_insert]
  · exact False.elim (hn (by decide +kernel))
  · refine ⟨7,by decide +kernel,by decide,?_⟩
    have hu₁ : units 6 = {1,5} := by decide +kernel
    rw [prime_formula (by decide +kernel : Nat.Prime 7),rate,phi,hu₁]
    norm_num [avg,harm,Finset.sum_range_succ,Finset.sum_insert]
  · exact False.elim (hn (by decide +kernel))
  · refine ⟨11,by decide +kernel,by decide,?_⟩
    have hu₁ : units 8 = {1,3,5,7} := by decide +kernel
    rw [prime_formula (by decide +kernel : Nat.Prime 11),rate,phi,hu₁]
    norm_num [avg,harm,Finset.sum_range_succ,Finset.sum_insert]
  · refine ⟨11,by decide +kernel,by decide,?_⟩
    have hu₁ : units 9 = {1,2,4,5,7,8} := by decide +kernel
    rw [prime_formula (by decide +kernel : Nat.Prime 11),rate,phi,hu₁]
    norm_num [avg,harm,Finset.sum_range_succ,Finset.sum_insert]
  · refine ⟨11,by decide +kernel,by decide,?_⟩
    have hu₁ : units 10 = {1,3,7,9} := by decide +kernel
    rw [prime_formula (by decide +kernel : Nat.Prime 11),rate,phi,hu₁]
    norm_num [avg,harm,Finset.sum_range_succ,Finset.sum_insert]
  · exact False.elim (hn (by decide +kernel))
  · refine ⟨13,by decide +kernel,by decide,?_⟩
    have hu₁ : units 12 = {1,5,7,11} := by decide +kernel
    rw [prime_formula (by decide +kernel : Nat.Prime 13),rate,phi,hu₁]
    norm_num [avg,harm,Finset.sum_range_succ,Finset.sum_insert]
  · exact False.elim (hn (by decide +kernel))
  · refine ⟨17,by decide +kernel,by decide,?_⟩
    have hu₁ : units 14 = {1,3,5,9,11,13} := by decide +kernel
    rw [prime_formula (by decide +kernel : Nat.Prime 17),rate,phi,hu₁]
    norm_num [avg,harm,Finset.sum_range_succ,Finset.sum_insert]
  · refine ⟨17,by decide +kernel,by decide,?_⟩
    have hu₁ : units 15 = {1,2,4,7,8,11,13,14} := by decide +kernel
    rw [prime_formula (by decide +kernel : Nat.Prime 17),rate,phi,hu₁]
    norm_num [avg,harm,Finset.sum_range_succ,Finset.sum_insert]

lemma first_intervals {b : ℕ} (hb : 2 ≤ b) (hu : b < 521) (hn : ¬ b.Prime) :
    Beaten b := by
  by_cases hs : b < 16
  · exact below_sixteen hb hs hn
  by_cases hz0 : b ≤ 17
  · exact short_interval hb hn 16 17 4 5 17 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz1 : b ≤ 19
  · exact short_interval hb hn 18 19 4 5 19 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz2 : b ≤ 23
  · exact short_interval hb hn 20 23 4 5 23 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz3 : b ≤ 24
  · exact short_interval hb hn 24 24 4 5 29 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz4 : b ≤ 29
  · exact short_interval hb hn 25 29 5 5 29 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz5 : b ≤ 31
  · exact short_interval hb hn 30 31 5 5 31 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz6 : b ≤ 35
  · exact short_interval hb hn 32 35 5 6 37 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz7 : b ≤ 41
  · exact short_interval hb hn 36 41 6 6 41 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz8 : b ≤ 47
  · exact short_interval hb hn 42 47 6 6 47 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz9 : b ≤ 53
  · exact short_interval hb hn 48 53 7 6 53 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz10 : b ≤ 61
  · exact short_interval hb hn 54 61 7 6 61 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz11 : b ≤ 71
  · exact short_interval hb hn 62 71 8 7 71 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz12 : b ≤ 83
  · exact short_interval hb hn 72 83 9 7 83 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz13 : b ≤ 97
  · exact short_interval hb hn 84 97 9 7 97 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz14 : b ≤ 113
  · exact short_interval hb hn 98 113 10 7 113 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz15 : b ≤ 131
  · exact short_interval hb hn 114 131 11 8 131 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz16 : b ≤ 151
  · exact short_interval hb hn 132 151 12 8 151 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz17 : b ≤ 173
  · exact short_interval hb hn 152 173 13 8 173 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz18 : b ≤ 197
  · exact short_interval hb hn 174 197 14 8 197 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz19 : b ≤ 223
  · exact short_interval hb hn 198 223 14 8 223 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz20 : b ≤ 251
  · exact short_interval hb hn 224 251 15 8 251 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz21 : b ≤ 283
  · exact short_interval hb hn 252 283 16 9 283 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz22 : b ≤ 317
  · exact short_interval hb hn 284 317 17 9 317 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz23 : b ≤ 353
  · exact short_interval hb hn 318 353 18 9 353 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz24 : b ≤ 397
  · exact short_interval hb hn 354 397 19 9 397 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz25 : b ≤ 443
  · exact short_interval hb hn 398 443 21 9 443 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  by_cases hz26 : b ≤ 491
  · exact short_interval hb hn 444 491 22 9 491 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])
  exact short_interval hb hn 492 520 22 10 521 (by omega) (by decide +kernel)
      (by norm_num [avg,harm,Finset.sum_range_succ])

end Steps.Slope
