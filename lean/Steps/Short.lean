import Steps.Check

/-! A kernel-checkable certificate for the shortest primitive progressions. -/

-- Only definitional reduction is needed, including for the finite tests.
noncomputable section

namespace Steps.Cert

open Nat Finset

noncomputable def total (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => total a b n * (a + n * b)

lemma total_eq (a b m : ℕ) : total a b m = ∏ i ∈ range m, (a + i * b) := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total, ih, prod_range_succ]

def once (Q F : ℕ) : ℕ :=
  let g := Nat.gcd Q F
  g / Nat.gcd g (F / g)

def clean (Q h : ℕ) : Bool :=
  scan (fun i => decide (Q % ((i + 2) ^ 2) ≠ 0)) (h - 1)

private lemma once_simple {Q F p : ℕ} (hp : p.Prime) (hn : ¬p ^ 2 ∣ Q)
    (h : p ∣ once Q F) : ¬p ^ 2 ∣ F := by
  let g := Q.gcd F
  have hg : g ∣ F := Nat.gcd_dvd_right _ _
  have hw : p ∣ g := dvd_trans h (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g (F / g)))
  have ng : ¬p ^ 2 ∣ g := fun hh => hn (dvd_trans hh (Nat.gcd_dvd_left _ _))
  intro hc
  rw [sq, ← Nat.mul_div_cancel' hg, ← Nat.mul_div_cancel' hw, mul_assoc] at hc
  have he := hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hc)
  have hs : ¬ p ∣ g / p := fun hu => ng (by rw [sq]; exact (Nat.dvd_div_iff_mul_dvd hw).mp hu)
  have hv := he.resolve_left hs
  rw [Nat.mul_div_cancel' hw] at hv
  exact ng (by
    rw [sq]
    exact dvd_trans (Nat.mul_dvd_mul_right (Nat.dvd_gcd hw hv) p)
      ((Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left g (F / g))).mp h))

lemma once_sound {m a b S h Q : ℕ} (ha : 0 < a) (hs : Covers m a b S)
    (ht : top m a b ≤ h) (hq : clean Q h = true) : once Q (total a b m) ∣ S := by
  rw [total_eq]
  let F := ∏ i ∈ range m, (a + i * b)
  have hg : once Q F ∣ Q.gcd F := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  by_cases h0 : k = 0
  · simp [h0]
  have hh := dvd_trans (dvd_pow_self p h0) hd
  have hf : p ∣ F := dvd_trans (dvd_trans hh hg) (Nat.gcd_dvd_right _ _)
  obtain ⟨i, hi, hpd⟩ := (hp.prime.dvd_finset_prod_iff (fun i => a + i * b)).mp hf
  have hi' := mem_range.mp hi
  have hp2 := hp.two_le
  have hle := (Nat.le_of_dvd (by omega) hpd).trans ((term_le hi').trans ht)
  have hn : ¬p ^ 2 ∣ Q := by
    have htest := scan_sound hq (p - 2) (by omega)
    rw [Nat.sub_add_cancel hp2, decide_eq_true_eq] at htest
    exact fun he => htest (Nat.mod_eq_zero_of_dvd he)
  have hnf := once_simple hp hn hh
  have h1 : k = 1 := by
    by_contra hb
    exact hnf (dvd_trans (Nat.pow_dvd_of_le_of_pow_dvd (show 2 ≤ k by omega) hd)
      (dvd_trans hg (Nat.gcd_dvd_right _ _)))
  rw [h1, pow_one]
  exact (hs i hi' p hp hpd).resolve_left fun hv => hnf
    (dvd_trans hv (dvd_prod_of_mem (fun i => a + i * b) hi))

def quick (l h W Q : ℕ) : Bool :=
  scan (fun j =>
    let b := j + 1
    scan (fun i =>
      let a := i + 1
      decide (b = 1 ∧ a ≤ l) || decide (1 < Nat.gcd a b) ||
        decide (W < once Q (total a b l))) (h - (l - 1) * b)) (h / (l - 1))

def shortOK (m P Q : ℕ) : Bool :=
  decide (0 < P) && allFactors m P && clean Q (m ^ 2) &&
    quick m (m ^ 2) (P * 2 ^ (m / 64)) Q

def Resolves (m : ℕ) : Prop :=
  ∀ a b S : ℕ, 0 < a → 0 < b → a.Coprime b → 0 < S → S ≤ window m →
    Covers m a b S → top m a b ≤ m ^ 2 → b = 1 ∧ a ≤ m

theorem short_sound {m P Q : ℕ} (hm : 4 ≤ m) (h : shortOK m P Q = true) : Resolves m := by
  intro a b S ha hb hab hS hw hs ht
  simp only [shortOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc := window_cert (le_refl m) h.1.1.1 h.1.1.2
  have he := (Nat.le_of_dvd hS (once_sound ha hs ht h.1.2)).trans (hw.trans hc)
  unfold top at ht
  have hl : b ≤ m ^ 2 / (m - 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  have hq := scan_sound h.2 (b - 1) (by omega)
  rw [Nat.sub_add_cancel hb] at hq
  have hv := scan_sound hq (a - 1) (by omega)
  simp only [Nat.sub_add_cancel ha, Bool.or_eq_true, decide_eq_true_eq] at hv
  exact (hv.resolve_right he.not_gt).resolve_right
    (by rw [hab.gcd_eq_one]; omega)

end Steps.Cert
