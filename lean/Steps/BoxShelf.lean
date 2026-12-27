import Steps.BoxWindows
import Steps.BoxShelfCost

/-! Count a multiplicative interval of roots by untranslated boxes. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N a b P V : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

lemma Points.shelf (h : Points m N a b S t x) (hm : 0 < m)
    (ht : top m a b ≤ m*b) (hg : ∀ i ∈ S, m < t i*N^3)
    (hl : ∀ i ∈ S, m*P < x i*N) {i : ℕ} (hi : i ∈ S) :
    m^2*P^2 ≤ N^5*b ∧ t i*(m*P^2) ≤ N^2*b := by
  have hh := (h.size hi).1.trans ht
  have hs : m^2*P^2 ≤ x i^2*N^2 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left (hl _ hi).le 2
  have hx : x i^2 ≤ N^3*b := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ ≤ t i*N^3*x i^2 := Nat.mul_le_mul_right _ (hg _ hi).le
      _ = N^3*(t i*x i^2) := by ring
      _ ≤ N^3*(m*b) := Nat.mul_le_mul_left _ hh
      _ = _ := by ring
  refine ⟨hs.trans ((Nat.mul_le_mul_right _ hx).trans_eq (by ring)),?_⟩
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ = t i*(m^2*P^2) := by ring
    _ ≤ t i*(x i^2*N^2) := Nat.mul_le_mul_left _ hs
    _ = t i*x i^2*N^2 := by ring
    _ ≤ (m*b)*N^2 := Nat.mul_le_mul_right _ hh
    _ = _ := by ring

theorem count_shelf (h : Points m N a b S t x) (hn : Nat.factorial 10 ≤ N)
    (hm : N^2 ≤ m) (hp : 0 < P) (hb : 0 < b) (hc : a.Coprime b)
    (ht : top m a b ≤ m*b) (hd : top m a b ≤ m^4) (hr : Rate m N)
    (hz : N^180*b^13 ≤ m^30)
    (hg : ∀ i ∈ S, m < t i*N^3)
    (hl : ∀ i ∈ S, m*P < x i*N) (hu : ∀ i ∈ S, x i ≤ m*P) :
    S.card*N ≤ 42*m := by
  have hn' : 10 ≤ N := le_trans (by decide) hn
  have hm' : 10 ≤ m := hn'.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hm)
  rcases S.eq_empty_or_nonempty with h₀|⟨z,hz'⟩
  · simp [h₀]
  let V := N^2*b/(m*P^2)
  have hv (i) (hi : i ∈ S) : t i ≤ V :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr
      (h.shelf (by omega) ht hg hl hi).2
  have hs := (h.shelf (by omega) ht hg hl hz').1
  refine windows (x:=x) (C:=21) (U:=P*N^2) (K:=N) (by positivity) (by omega) (by omega)
    (by rwa [← pow_two]) (fun i hi => ?_) ?_
  · exact (Nat.mul_le_mul_right _ (hu _ hi)).trans_eq (by ring)
  intro R hR X hw
  have hj := (h.sub hR).grid hc hm (hm'.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)) hd hw
    (Nat.zero_le _) (V:=V) (fun i hi => ⟨by simpa using hv _ (hR hi),Nat.zero_le _⟩)
  have := hj.ten hc hr.charges (shelf_six hn hb hs hz)
    (shelf_ten hn hb hs (Nat.div_mul_le_self _ _) hz)
  omega


end

end Steps.Box
