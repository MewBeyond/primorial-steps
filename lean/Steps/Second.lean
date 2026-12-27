import Steps.WideCarrier
import Steps.Odd
import Steps.Starts

/-! The initial range of differences that do not divide the start. -/

namespace Steps

open Nat Finset

def RangeAt (m N d : ℕ) : Prop :=
  HeightRange m (top m (N / N.gcd d) (d / N.gcd d))

def OddForm (k m N d : ℕ) : Prop :=
  ∃ a g : ℕ, 0 < a ∧ a ≤ m ∧ a.Coprime 2 ∧ 0 < g ∧ N = g * a ∧ d = g * 2 ∧
    Full k g ∧ (primorial (top m a 2) / 2) ^ k ∣ g

theorem odd_form_sound {k m N d : ℕ} (hk : 2 ≤ k) (hm : 6 ≤ m) (h : OddForm k m N d) :
    Progression k m N d ∧ ¬d ∣ N ∧ ReducedCap m N d := by
  obtain ⟨a, g, ha, hu, ho, hg, rfl, rfl, hfull, he⟩ := h
  have hshape := shape_iff (g := g) (k := k) (by omega : 2 ≤ m) ha ho hg
  rw [odd_weight hk hm ha hu ho] at hshape
  refine ⟨hshape.mpr ⟨hfull, he⟩, ?_, ?_⟩
  · intro h
    have hd := Nat.dvd_of_mul_dvd_mul_left hg h
    exact Nat.prime_two.coprime_iff_not_dvd.mp ho.symm hd
  · unfold ReducedCap
    rw [Nat.gcd_mul_left, ho.gcd_eq_one, mul_one, Nat.mul_div_cancel_left _ hg,
      Nat.mul_div_cancel_left _ hg]
    unfold top
    rw [sq]
    have := Nat.mul_le_mul_right m hm
    omega

theorem second_band {m k N d : ℕ} (hk : 2 ≤ k) (hm : 2 ^ 33 ≤ m) (hp : PrimeTest m)
    (hn : 0 < N) (hd : 0 < d) (hw : d ≤ secondWindow m ^ k * 2) :
    Progression k m N d ∧ ¬d ∣ N ∧ RangeAt m N d ↔ OddForm k m N d := by
  constructor
  · rintro ⟨hf, hnd, hr⟩
    let g := N.gcd d
    let a := N / g
    let b := d / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
    have he : g * a = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
    have he' : g * b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
    have ha := Nat.pos_of_mul_pos_left (he.symm ▸ hn : 0 < g * a)
    have hb := Nat.pos_of_mul_pos_left (he'.symm ▸ hd : 0 < g * b)
    have hb' : 2 ≤ b := by
      by_contra! h
      have h1 : g = d := by rwa [show b = 1 by omega, mul_one] at he'
      exact hnd (h1 ▸ (show g ∣ N from Nat.gcd_dvd_left _ _))
    have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
    have hf' : Progression k m (g * a) (g * b) := by rwa [he, he']
    have hh := (shape_iff (by omega : 2 ≤ m) ha hab hg).mp hf'
    have hs : weight k m a b ≤ secondWindow m := by
      apply (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
      exact (Nat.mul_le_mul (Nat.le_of_dvd hg hh.2) hb').trans (he'.trans_le hw)
    obtain ⟨hb2, hu⟩ := second_rigidity hm hp ha hb' hab (weight_pos _ _ _ _) hs
      (weight_cover hk ha m b) hr
    rw [hb2] at hab he' hh
    rw [odd_weight hk (by omega) ha hu hab] at hh
    exact ⟨a, g, ha, hu, hab, hg, he.symm, he'.symm, hh⟩
  · intro h
    obtain ⟨hf, hnd, ht⟩ := odd_form_sound hk (by omega) h
    exact ⟨hf, hnd, Or.inl ht⟩

theorem second_low {m k N d : ℕ} (hk : 2 ≤ k) (hm : 2 ^ 33 ≤ m) (hp : PrimeTest m)
    (hn : 0 < N) (hd : 0 < d) (hw : d ≤ secondWindow m ^ k * 2) :
    Progression k m N d ∧ ¬d ∣ N ∧ ReducedCap m N d ↔ OddForm k m N d :=
  ⟨fun h => (second_band hk hm hp hn hd hw).mp ⟨h.1, h.2.1, Or.inl h.2.2⟩,
    odd_form_sound hk (by omega)⟩

theorem second_all {m k N d : ℕ} (hk : 2 ≤ k) (hm : 2 ^ 33 ≤ m) (hp : PrimeTest m)
    (hl : Wide m) (hn : 0 < N) (hd : 0 < d) (hw : d ≤ secondWindow m ^ k * 2) :
    Progression k m N d ∧ ¬d ∣ N ↔ OddForm k m N d :=
  ⟨fun h => (second_band hk hm hp hn hd hw).mp ⟨h.1, h.2, Or.inr (Or.inr hl)⟩,
    fun h => let ⟨hf, hnd, _⟩ := odd_form_sound hk (by omega) h; ⟨hf, hnd⟩⟩

end Steps
