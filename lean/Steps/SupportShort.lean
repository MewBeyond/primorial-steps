import Steps.PrimeCount

/-! The five short lengths in the support rigidity proof. -/

namespace Steps

open Finset Nat

namespace Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private def modulus : ℕ :=
  0x241d69ae04f24613da245f9c09117c83a1933ebb180735a0b192168f00a01fde7380b981302f44f87c2eed448d6d5e528d421acdd5f5dbe

private theorem modulus_ok : clean modulus 256 = true := by decide +kernel

private theorem gcd_subproduct {m a b : ℕ} (ha : 0 < a) (ht : top m a b ≤ 256) :
    Nat.gcd modulus (total a b m) ∣ support m a b := by
  rw [total_eq]
  let F := ∏ i ∈ range m, (a+i*b)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  have hu := dvd_trans (dvd_pow_self p he) hd
  obtain ⟨i,hi,hv⟩ := (hp.prime.dvd_finset_prod_iff (fun i => a+i*b)).mp
    (dvd_trans hu (Nat.gcd_dvd_right modulus F))
  have hle := (Nat.le_of_dvd (by omega : 0 < a+i*b) hv).trans
    ((term_le (mem_range.mp hi)).trans ht)
  have h₂ := hp.two_le
  have ht' := scan_sound modulus_ok (p-2) (by omega)
  rw [Nat.sub_add_cancel h₂,decide_eq_true_eq] at ht'
  have he' : e = 1 := by
    by_contra hn
    exact ht' (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_of_le_of_pow_dvd
      (by omega : 2 ≤ e) hd) (Nat.gcd_dvd_left modulus F)))
  rw [he',pow_one]
  exact dvd_prod_of_mem (fun p => p) (term_prime ha (mem_range.mp hi) hp hv)

private noncomputable def suppTest (m P : ℕ) : Bool :=
  allFactors m P && scan (fun j =>
    let b := j+1
    scan (fun i =>
      let a := i+1
      decide (b = 1 ∧ a ≤ m) || decide (1 < Nat.gcd a b) ||
        decide (P < Nat.gcd modulus (total a b m))) (256-(m-1)*b)) (256/(m-1))

private lemma supp_sound {m P a b : ℕ} (hm : 4 ≤ m) (hu : m ≤ 8) (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (hw : support m a b ≤ window m)
    (hp : 0 < P) (hc : suppTest m P = true) : b = 1 ∧ a ≤ m := by
  have ht := short_support_height hm hu ha hab hw
  rw [suppTest,Bool.and_eq_true] at hc
  have he := (Nat.le_of_dvd (support_pos _ _ _) (gcd_subproduct ha ht)).trans
    (hw.trans (window_cert (le_refl m) hp hc.1))
  rw [show m/64 = 0 by omega,pow_zero,mul_one] at he
  unfold top at ht
  have hl : b ≤ 256/(m-1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have hq := scan_sound hc.2 (b-1) (by omega)
  rw [Nat.sub_add_cancel hb] at hq
  have hj := scan_sound hq (a-1) (by omega)
  rw [Nat.sub_add_cancel ha] at hj
  simp only [Bool.or_eq_true,decide_eq_true_eq,hab.gcd_eq_one,lt_self_iff_false,
    not_lt.mpr he,or_false] at hj
  exact hj

theorem short_support {m a b : ℕ} (hm : 4 ≤ m) (hu : m ≤ 8) (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) (hw : support m a b ≤ window m) :
    b = 1 ∧ a ≤ m := by
  rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl
  · exact supp_sound (P := 6) hm hu ha hb hab hw (by decide) (by decide +kernel)
  · exact supp_sound (P := 30) hm hu ha hb hab hw (by decide) (by decide +kernel)
  · exact supp_sound (P := 30) hm hu ha hb hab hw (by decide) (by decide +kernel)
  · exact supp_sound (P := 210) hm hu ha hb hab hw (by decide) (by decide +kernel)
  · exact supp_sound (P := 210) hm hu ha hb hab hw (by decide) (by decide +kernel)

end Cert

end Steps
