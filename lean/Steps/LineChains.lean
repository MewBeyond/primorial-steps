import Steps.LineLimit
import Steps.CutFactorial
import Steps.PowerTower

/-! Two concrete exhaustions, global and local. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
open DirichletCharacter

theorem Adequate.exhausts {bs : ℕ → ℕ} (ha : Adequate bs) : Exhausts bs Set.univ := by
  constructor
  · filter_upwards [ha 1 (by decide) 1 le_rfl] with n hn
    exact ⟨hn.1,Set.mem_univ _⟩
  intro q hq _ χ z hl hu _
  obtain ⟨Q,hQ,hd,B,hB,hb⟩ := varied χ (s:=z) (by linarith) hu
  filter_upwards [ha Q hQ B hB] with n hn
  exact ⟨hd.trans hn.2.1,hb (bs n) hn.1 hn.2.1 hn.2.2⟩

theorem global_edge : edge Set.univ = 1/2 ↔ PrimitiveGRH := by
  rw [edge_iff]
  exact ⟨fun h => strip_primitive (fun q _ => h q (Set.mem_univ _)),
    fun h q _ _ => primitive_strip h q⟩

def powers (a : ℕ) (n : ℕ) := a^(n+1)

theorem powers_exhaust {a : ℕ} (ha : 2 ≤ a) : Exhausts (powers a) (Set.range (powers a)) := by
  constructor
  · refine Eventually.of_forall fun n => ⟨?_,Set.mem_range_self n⟩
    exact pow_pos (show 0 < a by omega) _
  rintro q hq ⟨d,rfl⟩ χ z hl hu _
  haveI : NeZero a := ⟨by omega⟩
  change DirichletCharacter ℂ (a^(d+1)) at χ
  obtain ⟨N,hN⟩ := eventually_atTop.1 (periods_nonzero (NeZero.pos (a^(d+1))) (fun i => χ i)
    (by simp) (fun i n => by simp [Nat.cast_add,Nat.cast_mul]) (by linarith : 0 < z.re) hu)
  filter_upwards [eventually_ge_atTop (N+d)] with e he
  unfold powers
  refine ⟨pow_dvd_pow a (by omega),?_⟩
  rw [same_support,show e+1=d+1+(e-d) by omega,pow_add a (d+1) (e-d)]
  exact hN _ ((show N ≤ e-d by omega).trans
    ((Nat.lt_two_pow_self (n:=e-d)).le.trans (Nat.pow_le_pow_left ha _)))

theorem powers_edge {a : ℕ} :
    edge (Set.range (powers a)) = 1/2 ↔ ∀ n, ∀ [NeZero (powers a n)], RightFree (powers a n) := by
  rw [edge_iff]
  constructor
  · exact fun h n _ => h _ (Set.mem_range_self n)
  · rintro h _ _ ⟨n,rfl⟩
    exact h n

end

end Steps.Inverse
