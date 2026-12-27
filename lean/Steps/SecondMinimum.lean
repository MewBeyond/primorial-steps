import Steps.SecondStarts
import Steps.PrimeInput

/-! Extremal statements with the local tests and the external inputs separated. -/

namespace Steps

open Nat

def Nondiv (k m d : ℕ) : Prop :=
  0 < d ∧ ∃ N : ℕ, 0 < N ∧ Progression k m N d ∧ ¬d ∣ N

def LowNondiv (k m d : ℕ) : Prop :=
  0 < d ∧ ∃ N : ℕ, 0 < N ∧ Progression k m N d ∧ ¬d ∣ N ∧ ReducedCap m N d

private lemma lower_second {m k N d : ℕ} (hk : 2 ≤ k) (hm : 2 ^ 33 ≤ m) (hp : PrimeTest m)
    (hn : 0 < N) (hd : 0 < d) (hf : Progression k m N d) (hnd : ¬d ∣ N) (hr : RangeAt m N d) :
    oddScale m k * 2 ≤ d := by
  rcases le_or_gt d (secondWindow m ^ k * 2) with hw | hw
  · obtain ⟨a, g, ha, hu, ho, hg, rfl, he, _, _⟩ :=
      (second_band hk hm hp hn hd hw).mp ⟨hf, hnd, hr⟩
    exact (odd_minimum hk (by omega : 6 ≤ m)).2
      (show ∃ a g : ℕ, 0 < a ∧ a ≤ m ∧ a.Coprime 2 ∧ 0 < g ∧
        d = g * 2 ∧ Progression k m (g * a) d from ⟨a, g, ha, hu, ho, hg, he, hf⟩)
  exact (second_in_window _ _).trans hw.le

theorem second_minimum_low {m k : ℕ} (hk : 2 ≤ k) (hm : 2 ^ 33 ≤ m) (hp : PrimeTest m) :
    IsLeast {d : ℕ | LowNondiv k m d} (oddScale m k * 2) := by
  have h := second_canonical hk (by omega : 6 ≤ m)
  have hg : 0 < oddScale m k := Nat.pow_pos (half_pos (by omega))
  refine ⟨⟨Nat.mul_pos hg (by decide), _, hg, odd_form_sound hk (by omega) h⟩, ?_⟩
  rintro d ⟨hd, N, hn, hf, hnd, hr⟩
  exact lower_second hk hm hp hn hd hf hnd (Or.inl hr)

theorem second_minimum {m k : ℕ} (hk : 2 ≤ k) (hm : 2 ^ 33 ≤ m) (hp : PrimeTest m)
    (hl : Wide m) :
    IsLeast {d : ℕ | Nondiv k m d} (oddScale m k * 2) := by
  obtain ⟨hd, N, hn, hf, hnd, _⟩ := (second_minimum_low hk hm hp).1
  refine ⟨⟨hd, N, hn, hf, hnd⟩, ?_⟩
  rintro d ⟨hd', x, hx, hf', hnd'⟩
  exact lower_second hk hm hp hx hd' hf' hnd' (Or.inr (Or.inr hl))

theorem eventual_second (hp : ThirdEstimate) (h : (∃ C : ℕ, 0 < C ∧ Split32 C) ∨
    (∃ K : ℕ, 0 < K ∧ IntegerABC K)) :
    ∃ L : ℕ, ∀ m ≥ L, ∀ k ≥ 2, IsLeast {d : ℕ | Nondiv k m d} (oddScale m k * 2) := by
  obtain ⟨L, hL⟩ := eventual_wide h
  exact ⟨L, fun m hm _ hk =>
    second_minimum hk (hL m hm).1 (prime_test hp (hL m hm).1) (hL m hm).2⟩

end Steps
