import Steps.Quadratic
import Steps.Local

/-! The primitive reduction and unconditional classification. -/

namespace Steps

open Finset Nat

/-- A dilated interval with its entire forced prime support. -/
def Normal (k m N d : ℕ) : Prop :=
  Full k d ∧ ∃ a : ℕ, 0 < a ∧ a ≤ m ∧ N = a * d ∧ primorial (a + m - 1) ^ k ∣ d

def Fits (k m d : ℕ) : Prop :=
  0 < d ∧ ∃ N : ℕ, 0 < N ∧ Progression k m N d

def ReducedCap (m N d : ℕ) : Prop :=
  top m (N / N.gcd d) (d / N.gcd d) ≤ m ^ 2

def LowFits (k m d : ℕ) : Prop :=
  0 < d ∧ ∃ N : ℕ, 0 < N ∧ Progression k m N d ∧ ReducedCap m N d

lemma assemble {k m N d : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m)
    (hn : 0 < N) (hd : 0 < d) (hw : d ≤ window m ^ k)
    (rule : ∀ a b S : ℕ, 0 < a → 0 < b → a.Coprime b →
      0 < S → S ≤ window m → Covers m a b S →
      a = N / N.gcd d → b = d / N.gcd d → b = 1 ∧ a ≤ m) :
    Progression k m N d ↔ Normal k m N d := by
  constructor
  · intro h
    let g := N.gcd d
    let a := N / g
    let b := d / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
    have he : g * a = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
    have he' : g * b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
    have ha : 0 < a := Nat.pos_of_mul_pos_left (he.symm ▸ hn : 0 < g * a)
    have hb : 0 < b := Nat.pos_of_mul_pos_left (he'.symm ▸ hd : 0 < g * b)
    have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
    have hf : ∀ i < m, Full k (g * (a + i * b)) := by
      intro i hi
      rw [mul_add, he, mul_left_comm, he']
      exact h i hi
    have hfg := full_factor (by omega) hg hab hf
    have hr : rad g ≤ window m := by
      apply (Nat.pow_le_pow_iff_left (show k ≠ 0 by omega)).mp
      exact (Nat.le_of_dvd hg (full_rad hfg)).trans
        ((Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)).trans hw)
    obtain ⟨hb1, ham⟩ := rule a b _ ha hb hab (rad_pos _) hr (full_cover hk hg hf) rfl rfl
    rw [hb1, mul_one] at he'
    have hn' : N = a * d := by rw [← he, ← he', mul_comm]
    rw [hn'] at h
    have hh := (interval_iff hk hm ha ham hd).mp h
    exact ⟨hh.1, a, ha, ham, hn', hh.2⟩
  · rintro ⟨hf, a, ha, ham, rfl, ht⟩
    exact (interval_iff hk hm ha ham hd).mpr ⟨hf, ht⟩

lemma Normal.cap {k m N d : ℕ} (h : Normal k m N d) (hm : 4 ≤ m) : ReducedCap m N d := by
  obtain ⟨hf, a, _, ha, rfl, _⟩ := h
  unfold ReducedCap top
  rw [Nat.gcd_eq_right (dvd_mul_left d a), Nat.mul_div_cancel _ hf.1, Nat.div_self hf.1, mul_one]
  rw [sq]
  have := Nat.mul_le_mul_left m hm
  omega

/-- Unconditional classification in the quadratic range. -/
theorem low_band {k m N d : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m)
    (hn : 0 < N) (hd : 0 < d) (hw : d ≤ window m ^ k) :
    Progression k m N d ∧ ReducedCap m N d ↔ Normal k m N d := by
  have aux (ht : ReducedCap m N d) : Progression k m N d ↔ Normal k m N d := by
    apply assemble hk hm hn hd hw
    intro a b S ha hb hab hS hsw hs e f
    exact low_rigidity hm ha hb hab hS hsw hs (by rw [e, f]; exact ht)
  exact ⟨fun h => (aux h.2).mp h.1, fun h => ⟨(aux (h.cap hm)).mpr h, h.cap hm⟩⟩

end Steps
