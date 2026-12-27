import Steps.CubicPell

/-! The two end terms may share 2 and 3. Both primes are paid for. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma split_cube {p x y z u : ℕ} (hp : p.Prime) (hd : p ∣ x) (hn : ¬p ∣ y)
    (h₃ : ¬p ∣ 3) (hu : ¬p ∣ u) (he : 3*(x*y) = z^3*u) : p^3 ∣ x := by
  have hv : p ∣ z^3 * u := he ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
  have hq := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hv).resolve_right hu)
  have hx : p^3 ∣ 3*(x*y) := by rw [he];exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hq _) _
  have ht := ((hp.coprime_iff_not_dvd.mpr h₃).pow_left 3).dvd_of_dvd_mul_left hx
  exact ((hp.coprime_iff_not_dvd.mpr hn).pow_left 3).dvd_of_dvd_mul_right ht

lemma paid {p n Q s : ℕ} (hp : p.Prime) (hn : ¬p ∣ 6*Q*extra s) :
    ¬p ∣ 3 ∧ ¬p ∣ 54 ∧ ¬p ∣ 2^n*Q*extra s := by
  have hu : ¬p ∣ 6 := fun h => hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  refine ⟨fun h => hu (dvd_trans h (by decide)),?_,?_⟩
  · intro h
    exact hu (hp.dvd_of_dvd_pow (dvd_trans h (by decide : 54 ∣ 6^3)))
  intro h
  rcases hp.dvd_mul.mp h with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact hu (dvd_trans (hp.dvd_of_dvd_pow h) (by decide))
    exact hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  exact hn (dvd_mul_of_dvd_right h _)

lemma triple {w s x Q n : ℕ} (hq : 0 < Q) (hx : 0 < x) (hs : s^3 = x+27)
    (hw : w = 2^n*Q) (he : 3*s^6 = 3*27^2 + (w+4)^3*w*extra s) :
    ∀ i < 3, Full 3 ((6*Q*extra s)^3*(x+i*27)) := by
  have h : 3*(x*(x+54)) = (w+4)^3*(2^n*Q*extra s) := by
    rw [show s^6 = (s^3)^2 by ring,hs] at he
    rw [← hw]
    linarith only [he]
  have ht : 0 < 6*Q*extra s := by unfold extra;positivity
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [zero_mul,add_zero]
    apply full_with ht hx
    intro p hp hd
    by_cases hu : p ∣ 6*Q*extra s
    · exact .inl hu
    obtain ⟨h₁,h₂,h₃⟩ := paid (n := n) hp hu
    exact .inr (split_cube hp hd (fun hl => h₂ ((Nat.dvd_add_right hd).mp hl)) h₁ h₃ h)
  · rw [one_mul,← hs]
    exact full_mul (full_power ht) (full_power (Nat.pos_of_ne_zero (by intro h;subst s;simp at hs)))
  rw [show 2*27 = 54 by decide]
  apply full_with ht (by omega)
  intro p hp hd
  by_cases hu : p ∣ 6*Q*extra s
  · exact .inl hu
  obtain ⟨h₁,h₂,h₃⟩ := paid (n := n) hp hu
  rw [mul_comm x (x+54)] at h
  exact .inr (split_cube hp hd (fun hl => h₂ ((Nat.dvd_add_right hl).mp hd)) h₁ h₃ h)

end Steps.Spacing
