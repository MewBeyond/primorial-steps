import Steps.Liminf
import Steps.NeighborExponents

/-! Last-term exponents supplied by the power divisors, independent of any lower estimate. -/

namespace Steps.Tree

open Nat Finset
open scoped Classical
open Steps.Spacing

theorem Saving.attains {m k e v : ℕ} {f : ℕ → ℕ → ℕ} (h : Saving m k f e v) :
    Attains m k f (k*e) (k*e+v) := by
  obtain ⟨c,hc,h₀⟩ := h
  refine ⟨1,by decide,fun B _ => ?_⟩
  obtain ⟨N,d,hn,hd,hx,hr,hg⟩ := h₀ (B+16)
  refine ⟨N,d,hn,hd,by omega,hr,?_⟩
  obtain ⟨h₁,h₂⟩ := iterlog (x := top m N d) (by omega)
  have hu : 1 ≤ Grid.gain c (top m N d) := by
    apply Real.one_le_exp
    exact div_nonneg (mul_nonneg hc.le (by linarith)) (by linarith)
  have hv := (le_mul_of_one_le_left (by positivity) hu).trans hg
  rw [one_mul]
  exact_mod_cast hv

theorem Saving.upper {m k e v : ℕ} {f : ℕ → ℕ → ℕ} (h : Saving m k f e v)
    (hm : 2 ≤ m) (hf : Statistic m f) (hv : 0 < v) :
    Spacing.index m k f ≤ ((k*e:ℕ):ℝ)/(k*e+v:ℕ) :=
  h.attains.approaches.real hm hf (by omega)

theorem upper_pair {m k u v : ℕ} (h : Results m k u v) (hm : 3 ≤ m) (hv : 0 < v) :
    Spacing.index m k difference ≤ ((k*(m*v-u):ℕ):ℝ)/(k*(m*v-u)+v:ℕ) ∧
    Spacing.index m k start ≤ ((k*((m-1)*v-u):ℕ):ℝ)/(k*((m-1)*v-u)+v:ℕ) :=
  ⟨h.2.1.upper (by omega) (difference_stat (by omega)) hv,
    h.2.2.upper (by omega) (start_stat _) hv⟩

end Steps.Tree
