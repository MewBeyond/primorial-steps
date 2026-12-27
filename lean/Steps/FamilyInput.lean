import Steps.ManyMarks
import Steps.CubicBuild
import Steps.Upstream

/-! From the real-power abc family to all the needed loss parameters. -/

namespace Steps.Pack

open Nat Finset
open scoped Classical

def RealFamily : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ M : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a+b=c → a.Coprime b →
    (c:ℝ) ≤ (M:ℝ) * (rad (a*b*c):ℝ) ^ (1+(1:ℝ)/(n:ℝ))

theorem RealFamily.integer (h : RealFamily) : IntegerFamily := by
  intro e he
  let n := e-1
  have hn : 1 ≤ n := by unfold n;omega
  obtain ⟨M,hM⟩ := h n hn
  have hp : 0 < M := by
    by_contra! hu
    have hh := hM 1 1 2 (by decide) (by decide) rfl (Nat.coprime_one_left _)
    rw [show M = 0 by omega,Nat.cast_zero,zero_mul] at hh
    norm_num at hh
  refine ⟨M^n,by positivity,?_⟩
  intro a b ha hb hc
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg _) (hM a b (a+b) ha hb rfl hc) n
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ : (1+(1:ℝ)/n)*n = (e:ℝ) := by
    rw [add_mul,one_mul,div_mul_cancel₀ _ hnp.ne',← Nat.cast_succ,show n.succ = e by unfold n;omega]
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),h₁,Real.rpow_natCast] at ht
  apply (Nat.cast_le (α := ℝ)).mp
  rwa [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]

lemma IntegerFamily.at_one (h : IntegerFamily) {e : ℕ} (he : 0 < e) :
    ∃ K : ℕ, 0 < K ∧ Slice e K := by
  by_cases h₁ : e = 1
  · subst e
    exact ⟨1,by decide,fun a c _ _ _ => by simpa using rad_pos (a*c*(a+c))⟩
  exact h _ (by omega)

lemma IntegerFamily.profiles (h : IntegerFamily) {m t : ℕ} (hm : 2 ≤ m) (ht : 1 ≤ t) :
    ∃ C : ℕ, 0 < C ∧ RadicalMarks m t C := by
  obtain _ | n := m
  · omega
  let d := 2^(n-1)
  have hn : 0 < n := by omega
  have hd : 0 < d := by unfold d;positivity
  obtain ⟨K,hK,hs⟩ := h.at_one (Nat.mul_pos hd ht)
  exact ⟨allowance n d t K,by unfold allowance;have := Nat.factorial_pos n;positivity,
    obtain_marks hn rfl ht hK hs⟩

lemma rad_le {n : ℕ} (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn (prod_primes_dvd _ (fun _ h => (Nat.prime_of_mem_primeFactors h).prime)
    (fun _ h => Nat.dvd_of_mem_primeFactors h))

lemma RadicalMarks.weaken {m t C : ℕ} (h : RadicalMarks m t C) :
    Spacing.Marks m t C :=
  fun a b ha hb hc => (h a b ha hb hc).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (rad_le hb)) _))

theorem all_losses {m : ℕ} (h : IntegerFamily) (hm : 2 ≤ m) : Spacing.AllLosses m := by
  intro t ht
  obtain ⟨C,hC,hh⟩ := h.profiles hm ht
  exact ⟨C,hC,hh.weaken⟩

theorem spacing_from_integer {m k : ℕ} (h : IntegerFamily) (hm : 3 ≤ m)
    (hk : 3 ≤ k) : Spacing.Lower m k :=
  Spacing.spacing_lower hm hk (all_losses h (by omega))

theorem spacing_from_real {m k : ℕ} (h : RealFamily) (hm : 3 ≤ m) (hk : 3 ≤ k)
    (hc : Spacing.Matched k) : Spacing.Lower m k ∧ Spacing.Fast m k :=
  Spacing.sharp hm hk hc (all_losses h.integer (by omega))

end Steps.Pack
