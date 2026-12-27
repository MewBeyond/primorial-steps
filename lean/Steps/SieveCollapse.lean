import Steps.SieveCarrier
import Steps.Obstruction

/-! A square-root factorial budget forces the quadratic height cap. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b H : ℕ} {γ δ : ℝ}
variable {S D k g K : ℕ}
set_option exponentiation.threshold 60000

lemma Carrier.quadratic (h : Carrier m a b S N K)
    (hn : 0 < N) (hp : 4*K ≤ N) (hm : 5 ≤ m) (ha : 0 < a)
    (hc : a.Coprime b) (hw : S^2 ≤ m^m) : top m a b ≤ m^2 := by
  obtain ⟨D,hd,hf,ht⟩ := h
  by_contra! hh
  have hu : m*(m-1) ≤ top m a b :=
    (Nat.mul_le_mul_left m (Nat.sub_le _ _)).trans (by rw [← sq]; exact hh.le)
  have hl := chord_lower (by omega) ha hc hd hf hu
  have hv := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hl N).trans ht) 2
  rw [mul_pow,pow_right_comm S N 2] at hv
  have he := hv.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw N))
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add] at he
  have hx := (Nat.pow_le_pow_iff_right (show 1 < m by omega)).mp he
  rw [Nat.sub_mul,one_mul] at hx
  have hm' : N*2 ≤ m*(N*2) := Nat.le_mul_of_pos_left _ (by omega)
  have hh' := Nat.sub_add_cancel hm'
  nlinarith only [hx,hh',Nat.mul_le_mul_left m hp,Nat.mul_le_mul_right N hm,hn]

theorem collapse (hγ : γ < 913/234) :
    ∀ᶠ m : ℕ in atTop, ∀ a b S : ℕ, 0 < a → 0 < b → a.Coprime b →
      0 < S → Covers m a b S → S^2 ≤ m^m →
      (top m a b:ℝ) ≤ (m:ℝ)^γ → top m a b ≤ m^2 := by
  obtain ⟨L,hL,hr⟩ := carrier_power hγ
  filter_upwards [hr,eventually_ge_atTop 5,(pIndex_limit (by omega : 0 < L)).eventually
    (eventually_ge_atTop (4*price L))] with m hh hm hp
  intro a b S ha hb hc hS hs hw ht
  exact (hh.2 _ _ _ ha hb hc hS hs ht).quadratic hh.1.pos hp hm ha hc hw

theorem bounded (K : ℕ) (hγ : γ < 913/234) :
    ∀ᶠ m : ℕ in atTop, ∀ a b S : ℕ, 0 < a → 0 < b → a.Coprime b →
      0 < S → Covers m a b S → S ≤ K^m →
      (top m a b:ℝ) ≤ (m:ℝ)^γ → top m a b ≤ m^2 := by
  filter_upwards [collapse hγ,eventually_ge_atTop (K^2)] with m hh hm
  intro a b S ha hb hc hS hs hw ht
  refine hh a b S ha hb hc hS hs ?_ ht
  exact (Nat.pow_le_pow_left hw 2).trans ((pow_right_comm K m 2).le.trans
    (Nat.pow_le_pow_left hm _))


end

end Steps.Sieve
