import Steps.Runs

/-! Explicit starts, including all multipliers before the first omitted prime. -/

namespace Steps

open Finset Nat

def Next (m q : ℕ) : Prop := q.Prime ∧ m < q ∧ ∀ p : ℕ, p.Prime → m < p → q ≤ p

def Smooth (m t : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ t → p ≤ m

lemma prime_cut {m p : ℕ} (hp : p.Prime) : p ∣ primorial m ↔ p ≤ m := by
  refine ⟨?_, prime_dvd_primorial hp⟩
  intro h
  obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finset_prod_iff (fun q => q)).mp h
  obtain ⟨hq, hq'⟩ := mem_filter.mp hq
  exact (Nat.le_of_dvd hq'.pos hd).trans (Nat.le_of_lt_succ (mem_range.mp hq))

lemma next_iff {m q : ℕ} : Next m q ↔ Missing (primorial m) q := by
  constructor
  · rintro ⟨hp, hl, ht⟩
    refine ⟨hp, fun h => hl.not_ge ((prime_cut hp).mp h), ?_⟩
    intro p hpr hu
    exact prime_dvd_primorial hpr (le_of_not_gt (fun h => hu.not_ge (ht p hpr h)))
  · rintro ⟨hp, hn, ht⟩
    refine ⟨hp, lt_of_not_ge (fun h => hn (prime_dvd_primorial hp h)), ?_⟩
    intro p hpr hu
    exact le_of_not_gt fun h => hu.not_ge ((prime_cut hpr).mp (ht _ hpr h))

theorem next_exists (m : ℕ) : ∃! q, Next m q := by
  simp only [next_iff]
  exact missing_exists (primorial_pos m)

lemma Next.power {m q k : ℕ} (hq : Next m q) (hk : 2 ≤ k) :
    Missing (primorial m ^ k) q := by
  have h := next_iff.mp hq
  exact ⟨h.1, fun hv => h.2.1 (h.1.dvd_of_dvd_pow hv),
    fun p hp hl => dvd_trans (h.2.2 p hp hl) (dvd_pow_self _ (by omega))⟩

lemma Next.upper {m q : ℕ} (hq : Next m q) (hm : 4 ≤ m) : q ≤ 2 * m :=
  (hq.power (by decide : 2 ≤ 2)).upper le_rfl hm (full_power (primorial_pos m)) (window_start m 2)

theorem low_minimizing_starts {k m N q : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m)
    (hn : 0 < N) (hq : Next m q) :
    Progression k m N (primorial m ^ k) ∧ ReducedCap m N (primorial m ^ k) ↔
      ∃ a : ℕ, 0 < a ∧ N = a * primorial m ^ k ∧ a + m ≤ q :=
  (low_runs hk hm le_rfl hn (Nat.pow_pos (primorial_pos m)) (window_start m k)
    (hq.power hk)).trans (and_iff_right (full_power (primorial_pos m)))

theorem minimizing_starts {k m N q : ℕ} (hk : 2 ≤ k) (hm : Long m)
    (hn : 0 < N) (hq : Next m q) :
    Progression k m N (primorial m ^ k) ↔
      ∃ a : ℕ, 0 < a ∧ N = a * primorial m ^ k ∧ a + m ≤ q :=
  (runs hk hm le_rfl hn (Nat.pow_pos (primorial_pos m)) (window_start m k)
    (hq.power hk)).trans (and_iff_right (full_power (primorial_pos m)))

lemma window_space {m : ℕ} (hm : 1025 ≤ m) : 2 * m ≤ 2 ^ (m / 64) := by
  have aux (n : ℕ) (h : 16 ≤ n) : 128 * (n + 1) ≤ 2 ^ n := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ n hh ih => rw [pow_succ]; omega
  exact le_trans (by omega) (aux (m / 64) (by omega))

lemma multiplier_window {m k t q : ℕ} (hm : 1025 ≤ m) (hq : Next m q) (ht : t ≤ q ^ k) :
    t * primorial m ^ k ≤ window m ^ k := by
  have hw := (hq.upper (by omega)).trans (window_space hm)
  rw [window, mul_pow, mul_comm t]
  exact Nat.mul_le_mul_left _ (ht.trans (Nat.pow_le_pow_left hw _))

lemma forced_smooth {m k t q : ℕ} (hq : Next m q) (ht : 0 < t) (hb : t < q ^ k)
    (hf : Full k (t * primorial m ^ k)) : Smooth m t := by
  intro p hp hd
  by_contra! h
  have hn : ¬p ∣ primorial m := fun hu => h.not_ge ((prime_cut hp).mp hu)
  have hg := ((hp.coprime_iff_not_dvd.mpr hn).pow_left k).pow_right k
  have hv := hg.dvd_of_dvd_mul_right (hf.2 p hp (dvd_mul_of_dvd_left hd _))
  exact hb.not_ge ((Nat.pow_le_pow_left (hq.2.2 p hp h) k).trans (Nat.le_of_dvd ht hv))

lemma smooth_full {m k t : ℕ} (ht : 0 < t) (hs : Smooth m t) :
    Full k (t * primorial m ^ k) := by
  refine ⟨Nat.mul_pos ht (Nat.pow_pos (primorial_pos m)), ?_⟩
  intro p hp hd
  apply dvd_mul_of_dvd_right
  apply pow_dvd_pow_of_dvd
  exact (hp.dvd_mul.mp hd).elim (fun h => prime_dvd_primorial hp (hs p hp h))
    (fun h => hp.dvd_of_dvd_pow h)

lemma Missing.multiplier {m q t k : ℕ} (hk : 2 ≤ k) (hq : Next m q) (ht : Smooth m t) :
    Missing (t * primorial m ^ k) q := by
  have h := hq.power hk
  refine ⟨hq.1, ?_, fun p hp hl => dvd_mul_of_dvd_right (h.2.2 p hp hl) _⟩
  exact fun hu => (hq.1.dvd_mul.mp hu).elim
    (fun hv => hq.2.1.not_ge (ht _ hq.1 hv)) h.2.1

theorem initial_steps {k m t q : ℕ} (hk : 2 ≤ k) (hm : Long m)
    (hq : Next m q) (ht : 0 < t) (hb : t < q ^ k) :
    Fits k m (t * primorial m ^ k) ↔ Smooth m t := by
  rw [steps_iff hk hm (multiplier_window hm.1 hq hb.le)]
  exact ⟨fun h => forced_smooth hq ht hb h.1, fun h => ⟨smooth_full ht h, dvd_mul_left _ _⟩⟩

theorem initial_starts {k m N t q : ℕ} (hk : 2 ≤ k) (hm : Long m) (hn : 0 < N)
    (hq : Next m q) (ht : 0 < t) (hb : t < q ^ k) :
    Progression k m N (t * primorial m ^ k) ↔
      Smooth m t ∧ ∃ a : ℕ, 0 < a ∧ N = a * (t * primorial m ^ k) ∧ a + m ≤ q := by
  have hd := Nat.mul_pos ht (Nat.pow_pos (primorial_pos m) : 0 < primorial m ^ k)
  have hw := multiplier_window hm.1 hq hb.le
  constructor
  · intro h
    have hs := (initial_steps hk hm hq ht hb).mp ⟨hd, N, hn, h⟩
    have hh := runs hk hm le_rfl hn hd hw (Missing.multiplier hk hq hs)
    exact ⟨hs, (hh.mp h).2⟩
  · rintro ⟨hs, h⟩
    exact (runs hk hm le_rfl hn hd hw (Missing.multiplier hk hq hs)).mpr ⟨smooth_full ht hs, h⟩

lemma next_pair {k m q r : ℕ} (hk : 2 ≤ k) (hq : Next m q) (hr : Next q r) :
    Missing (q ^ k * primorial m ^ k) r := by
  have h := hq.power hk
  refine ⟨hr.1, ?_, ?_⟩
  · intro hd
    rcases hr.1.dvd_mul.mp hd with hd | hd
    · exact hr.2.1.not_ge (Nat.le_of_dvd hq.1.pos (hr.1.dvd_of_dvd_pow hd))
    · exact (hq.2.1.trans hr.2.1).not_ge ((prime_cut hr.1).mp (hr.1.dvd_of_dvd_pow hd))
  · intro p hp hl
    rcases lt_trichotomy p q with h' | h' | h'
    · exact dvd_mul_of_dvd_right (h.2.2 _ hp h') _
    · subst p; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    · exact (hl.not_ge (hr.2.2 p hp h')).elim

theorem first_change {k m N q r : ℕ} (hk : 2 ≤ k) (hm : Long m)
    (hn : 0 < N) (hq : Next m q) (hr : Next q r) :
    Progression k m N (q ^ k * primorial m ^ k) ↔
      ∃ a : ℕ, 0 < a ∧ N = a * (q ^ k * primorial m ^ k) ∧ a + m ≤ r := by
  have hf : Full k (q ^ k * primorial m ^ k) := by
    rw [← mul_pow]
    exact full_power (Nat.mul_pos hq.1.pos (primorial_pos m))
  exact (runs hk hm le_rfl hn hf.1 (multiplier_window hm.1 hq le_rfl)
    (next_pair hk hq hr)).trans (and_iff_right hf)

end Steps
