import Steps.Bridge

/-! The initial spectrum and least positive difference. -/

namespace Steps

open Finset Nat

/-- Classification at arbitrary height. -/
theorem band {k m N d : ℕ} (hk : 2 ≤ k) (hm : Long m)
    (hn : 0 < N) (hd : 0 < d) (hw : d ≤ window m ^ k) :
    Progression k m N d ↔ Normal k m N d := by
  apply assemble hk hm.four hn hd hw
  intro a b S ha hb hab hS hsw hs _ _
  exact rigidity hm ha hb hab hS hsw hs

lemma canonical {k m d : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m)
    (hf : Full k d) (h : primorial m ^ k ∣ d) : LowFits k m d := by
  have hn : Normal k m d d := by
    refine ⟨hf, 1, by decide, by omega, (one_mul d).symm, ?_⟩
    rwa [show 1 + m - 1 = m by omega]
  have hi := interval_iff hk hm (by decide : 0 < 1) (by omega) hf.1
  rw [one_mul, show 1 + m - 1 = m by omega] at hi
  exact ⟨hf.1, d, hf.1, hi.mpr ⟨hf, h⟩, hn.cap hm⟩

lemma window_start (m k : ℕ) : primorial m ^ k ≤ window m ^ k :=
  Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by positivity)) _

lemma Normal.step {k m N d : ℕ} (h : Normal k m N d) :
    Full k d ∧ primorial m ^ k ∣ d := by
  obtain ⟨hf, a, ha, _, _, ht⟩ := h
  exact ⟨hf, dvd_trans (pow_dvd_pow_of_dvd (primorial_dvd (by omega : m ≤ a + m - 1)) k) ht⟩

theorem low_steps_iff {k m d : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) (hw : d ≤ window m ^ k) :
    LowFits k m d ↔ Full k d ∧ primorial m ^ k ∣ d := by
  refine ⟨?_, fun h => canonical hk hm h.1 h.2⟩
  rintro ⟨hd, N, hn, h⟩
  exact ((low_band hk hm hn hd hw).mp h).step

lemma LowFits.fits {k m d : ℕ} (h : LowFits k m d) : Fits k m d := by
  obtain ⟨hd, N, hn, hf, _⟩ := h
  exact ⟨hd, N, hn, hf⟩

theorem steps_iff {k m d : ℕ} (hk : 2 ≤ k) (hm : Long m) (hw : d ≤ window m ^ k) :
    Fits k m d ↔ Full k d ∧ primorial m ^ k ∣ d := by
  refine ⟨?_, fun h => (canonical hk hm.four h.1 h.2).fits⟩
  rintro ⟨hd, N, hn, h⟩
  exact ((band hk hm hn hd hw).mp h).step

theorem low_minimum {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    IsLeast {d : ℕ | LowFits k m d} (primorial m ^ k) := by
  refine ⟨canonical hk hm (full_power (primorial_pos m)) (dvd_refl _), ?_⟩
  intro d h
  change LowFits k m d at h
  rcases le_or_gt d (window m ^ k) with hw | hw
  · exact Nat.le_of_dvd h.1 ((low_steps_iff hk hm hw).mp h).2
  · exact (window_start m k).trans hw.le

theorem minimum {k m : ℕ} (hk : 2 ≤ k) (hm : Long m) :
    IsLeast {d : ℕ | Fits k m d} (primorial m ^ k) := by
  refine ⟨(canonical hk hm.four (full_power (primorial_pos m)) (dvd_refl _)).fits, ?_⟩
  intro d h
  change Fits k m d at h
  rcases le_or_gt d (window m ^ k) with hw | hw
  · exact Nat.le_of_dvd h.1 ((steps_iff hk hm hw).mp h).2
  · exact (window_start m k).trans hw.le

theorem squarefull_minimum {m : ℕ} (hm : Long m) :
    IsLeast {d : ℕ | Fits 2 m d} (primorial m ^ 2) := minimum (by decide) hm

theorem eventual_minimum {C : ℕ} (hc : 0 < C) (hf : Split32 C) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ k ≥ 2, IsLeast {d : ℕ | Fits k m d} (primorial m ^ k) := by
  refine ⟨max 1025 (4 ^ 59 * C ^ 2), ?_⟩
  intro m hm k hk
  have hl : 1025 ≤ m := by omega
  have hu : m ≤ m ^ 19 := by
    simpa using Nat.pow_le_pow_right (show 0 < m by omega) (by decide : 1 ≤ 19)
  exact minimum hk ⟨hl, Or.inl ⟨C, hc, hf, Or.inl (le_trans (by omega) hu)⟩⟩

theorem abc_minimum {K m k : ℕ} (hk : 0 < K) (hf : IntegerABC K)
    (hm : ABCSize K m) (h : 2 ≤ k) :
    IsLeast {d : ℕ | Fits k m d} (primorial m ^ k) :=
  minimum h (long_of_abc hk hf hm)

theorem eventual_of_integer_abc (h : ∃ K : ℕ, 0 < K ∧ IntegerABC K) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ k ≥ 2, IsLeast {d : ℕ | Fits k m d} (primorial m ^ k) := by
  obtain ⟨K, hk, hf⟩ := h
  obtain ⟨L, hl⟩ := eventual_test K
  exact ⟨L, fun m hm _ h' => abc_minimum hk hf (hl m hm) h'⟩

end Steps
