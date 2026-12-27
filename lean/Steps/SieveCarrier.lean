import Steps.SieveCover
import Steps.SieveTurn

/-! Quantitative comparison of prime support with a common multiple. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling Topology
variable {m N L a b H : ℕ} {γ δ : ℝ}
variable {S D k g K : ℕ}
set_option exponentiation.threshold 60000

def Carrier (m a b S N C : ℕ) :=
  ∃ D : ℕ, 0 < D ∧ (∀ i < m, a+i*b ∣ D) ∧ D^N ≤ S^N * m^(C*m)

theorem priced (hen : Enough L m N) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hS : 0 < S) (hs : Covers m a b S)
    (hh : N^12000*(top m a b)^234 ≤ m^913) :
    Carrier m a b S N (price L) := by
  have hr := hen.1
  have hn : 4 ≤ N := le_trans (by decide) hr.1
  have hm : N ≤ m := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hen.square
  have ht := broad_cut (by omega) hm hh
  have hu := broad_top hr.length hr.pos hh
  have he := hen.roots hb hc hh
  let E := largeRoots m (m/N) a b
  let Z := ∏ i ∈ E, (a+i*b)
  have hz : 0 < Z := prod_pos (fun _ _ => by omega)
  have hv : Z ≤ (m^4)^E.card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun _ hi => (term_le (mem_range.mp (mem_filter.mp hi).1)).trans hu)
  obtain ⟨B,hB,hw,hd⟩ := small_carrier (m/N)
  exact ⟨S*B^8*Z,by positivity,root_carrier ha hd hs ht,
    cost_estimate (by omega) (Nat.div_mul_le_self _ _) he hw hv⟩

theorem carrier_power (hγ : γ < 913/234) :
    ∃ L : ℕ, 500 ≤ L ∧ ∀ᶠ m : ℕ in atTop, Ready L m (pIndex L m) ∧
      ∀ a b S : ℕ, 0 < a → 0 < b → a.Coprime b → 0 < S → Covers m a b S →
      (top m a b:ℝ) ≤ (m:ℝ)^γ → Carrier m a b S (pIndex L m) (price L) := by
  obtain ⟨L,hL,hk⟩ := scale_for hγ
  refine ⟨L,by omega,?_⟩
  filter_upwards [enough hL] with m he
  have hr := he.1
  exact ⟨hr,fun _ _ _ ha hb hc hS hs hh => priced he ha hb hc hS hs
    (admissible_height hr hγ hk hh)⟩


end

end Steps.Sieve
