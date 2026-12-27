import Steps.Main

/-! The least prime not dividing the step governs the entire run. -/

namespace Steps

open Nat Finset

def Missing (d q : ℕ) : Prop :=
  q.Prime ∧ ¬q ∣ d ∧ ∀ p : ℕ, p.Prime → p < q → p ∣ d

theorem missing_exists {d : ℕ} (hd : 0 < d) : ∃! q, Missing d q := by
  have h : ∃ q : ℕ, q.Prime ∧ ¬q ∣ d := by
    obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (d + 1)
    exact ⟨q, hp, fun ht => (Nat.le_of_dvd hd ht).not_gt hq⟩
  obtain ⟨hp, hn⟩ := Nat.find_spec h
  refine ⟨Nat.find h, ⟨hp, hn, ?_⟩, ?_⟩
  · intro p hpr hl
    by_contra hh
    exact Nat.find_min h hl ⟨hpr, hh⟩
  · intro q hq
    exact le_antisymm (le_of_not_gt fun hh => hn (hq.2.2 _ hp hh))
      (Nat.find_min' h ⟨hq.1, hq.2.1⟩)

theorem doubled_primorial {m : ℕ} (hm : 4 ≤ m) : window m < primorial (2 * m) := by
  by_contra! h
  have hs : Covers m (m + 1) 1 (primorial (2 * m)) := by
    intro i hi p hp hd
    have hl := Nat.le_of_dvd (by omega) hd
    exact Or.inr (prime_dvd_primorial hp (by omega))
  have ht : top m (m + 1) 1 ≤ m ^ 2 := by
    unfold top
    rw [mul_one, sq]
    have := Nat.mul_le_mul_left m hm
    omega
  have hr := low_rigidity hm (Nat.succ_pos _) (by decide) (Nat.coprime_one_right _)
    (primorial_pos _) h hs ht
  exact (Nat.not_succ_le_self _ hr.2).elim

lemma Missing.upper {k m d q : ℕ} (hq : Missing d q) (hk : 2 ≤ k) (hm : 4 ≤ m)
    (hf : Full k d) (hw : d ≤ window m ^ k) : q ≤ 2 * m := by
  by_contra! hh
  have ht : primorial (2 * m) ^ k ∣ d := by
    apply power_product (fun _ t => (mem_filter.mp t).2)
    intro p ht
    obtain ⟨hp, hp'⟩ := mem_filter.mp ht
    exact hf.2 p hp' (hq.2.2 p hp' ((Nat.le_of_lt_succ (mem_range.mp hp)).trans_lt hh))
  exact (doubled_primorial hm).not_ge ((Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
    ((Nat.le_of_dvd hf.1 ht).trans hw))

theorem normal_iff {k m N d q : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m)
    (hw : d ≤ window m ^ k) (hq : Missing d q) :
    Normal k m N d ↔ Full k d ∧ ∃ a : ℕ, 0 < a ∧ N = a * d ∧ a + m ≤ q := by
  constructor
  · rintro ⟨hf, a, ha, _, he, ht⟩
    refine ⟨hf, a, ha, he, ?_⟩
    by_contra! h
    have hpd := prime_dvd_primorial hq.1 (show q ≤ a + m - 1 by omega)
    exact hq.2.1 (dvd_trans (dvd_pow_self _ (by omega : k ≠ 0))
      (dvd_trans (pow_dvd_pow_of_dvd hpd k) ht))
  · rintro ⟨hf, a, ha, he, ht⟩
    have hl := hq.upper hk hm hf hw
    refine ⟨hf, a, ha, by omega, he, power_product (fun _ t => (mem_filter.mp t).2) ?_⟩
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    have := mem_range.mp hp
    exact hf.2 p hp' (hq.2.2 p hp' (by omega))

lemma window_mono {m n : ℕ} (h : m ≤ n) : window m ≤ window n :=
  Nat.mul_le_mul (Nat.le_of_dvd (primorial_pos _) (primorial_dvd h))
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem low_runs {k m n N d q : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m)
    (hn : m ≤ n) (hx : 0 < N) (hd : 0 < d) (hw : d ≤ window m ^ k) (hq : Missing d q) :
    Progression k n N d ∧ ReducedCap n N d ↔
      Full k d ∧ ∃ a : ℕ, 0 < a ∧ N = a * d ∧ a + n ≤ q := by
  have hw' := hw.trans (Nat.pow_le_pow_left (window_mono hn) k)
  exact (low_band hk (hm.trans hn) hx hd hw').trans (normal_iff hk (hm.trans hn) hw' hq)

theorem runs {k m n N d q : ℕ} (hk : 2 ≤ k) (hm : Long m)
    (hn : m ≤ n) (hx : 0 < N) (hd : 0 < d) (hw : d ≤ window m ^ k) (hq : Missing d q) :
    Progression k n N d ↔ Full k d ∧ ∃ a : ℕ, 0 < a ∧ N = a * d ∧ a + n ≤ q := by
  have hw' := hw.trans (Nat.pow_le_pow_left (window_mono hn) k)
  exact (band hk (hm.mono hn) hx hd hw').trans (normal_iff hk (hm.four.trans hn) hw' hq)

theorem low_longest {k m d q : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m)
    (hw : d ≤ window m ^ k) (hq : Missing d q) (h : LowFits k m d) :
    IsGreatest {n : ℕ | LowFits k n d} (q - 1) ∧
      ∀ N : ℕ, 0 < N → (Progression k (q - 1) N d ∧ ReducedCap (q - 1) N d ↔ N = d) := by
  obtain ⟨hd, N, hn, hh⟩ := h
  obtain ⟨hf, a, ha, _, ht⟩ := (low_runs hk hm le_rfl hn hd hw hq).mp hh
  have hu : m ≤ q - 1 := by omega
  have aux (x : ℕ) (hx : 0 < x) :
      Progression k (q - 1) x d ∧ ReducedCap (q - 1) x d ↔ x = d := by
    rw [low_runs hk hm hu hx hd hw hq]
    constructor
    · rintro ⟨_, b, hb, he, hl⟩
      rwa [show b = 1 by omega, one_mul] at he
    · rintro rfl
      exact ⟨hf, 1, by decide, (one_mul _).symm, by omega⟩
  refine ⟨⟨⟨hd, d, hd, (aux d hd).mpr rfl⟩, ?_⟩, aux⟩
  intro n h
  change LowFits k n d at h
  obtain ⟨_, x, hx, h'⟩ := h
  rcases le_or_gt m n with hl | hl
  · obtain ⟨_, b, hb, _, ht'⟩ := (low_runs hk hm hl hx hd hw hq).mp h'
    omega
  · omega

theorem longest {k m d q : ℕ} (hk : 2 ≤ k) (hm : Long m)
    (hw : d ≤ window m ^ k) (hq : Missing d q) (h : Fits k m d) :
    IsGreatest {n : ℕ | Fits k n d} (q - 1) ∧
      ∀ N : ℕ, 0 < N → (Progression k (q - 1) N d ↔ N = d) := by
  have hh := (low_steps_iff hk hm.four hw).mpr ((steps_iff hk hm hw).mp h)
  obtain ⟨hl, ha⟩ := low_longest hk hm.four hw hq hh
  have hu := hl.2 hh
  have hw' := hw.trans (Nat.pow_le_pow_left (window_mono hu) k)
  refine ⟨⟨LowFits.fits hl.1, ?_⟩, ?_⟩
  · intro n hn
    rcases le_or_gt m n with hv | hv
    · have hw'' := hw.trans (Nat.pow_le_pow_left (window_mono hv) k)
      exact hl.2 ((low_steps_iff hk (hm.four.trans hv) hw'').mpr
        ((steps_iff hk (hm.mono hv) hw'').mp hn))
    · exact hv.le.trans hu
  · intro N hn
    rw [band hk (hm.mono hu) hn h.1 hw', ← low_band hk (hm.four.trans hu) hn h.1 hw']
    exact ha N hn

end Steps
