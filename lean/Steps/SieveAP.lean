import Steps.SieveWeight
import Steps.UnitNumber

/-! A divisibility condition picks one residue class, with endpoint error at most one. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

variable {m N a b d n R : ℕ}

def multiples (m a b d : ℕ) := (range m).filter fun i => d ∣ a+i*b

lemma count_low (hd : 0 < d) (hc : d.Coprime b) (a m : ℕ) :
    m/d ≤ (multiples m a b d).card := by
  obtain ⟨j,hj,h⟩ := Slope.slot hd hc a
  refine (card_range _).symm.le.trans (card_le_card_of_injOn (fun i => j+i*d) ?_ ?_)
  · intro i hi
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · calc
        _ < (i+1)*d := by dsimp;rw [add_mul,one_mul];omega
        _ ≤ m/d*d := Nat.mul_le_mul_right _ (mem_range.mp hi)
        _ ≤ _ := Nat.div_mul_le_self _ _
    · rw [add_mul,← add_assoc]
      exact dvd_add h (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  intro i hi l hl he
  exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)

lemma count_high (hc : d.Coprime b) (a m : ℕ) :
    (multiples m a b d).card ≤ m/d+1 := by
  refine le_trans ?_ (card_range (m/d+1)).le
  refine card_le_card_of_injOn (fun i => i/d) ?_ ?_
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (mem_filter.mp hi).1).le))
  intro i hi j hj he
  have hm : a+i*b ≡ a+j*b [MOD d] :=
    (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2).trans
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2).symm
  have hv : i%d = j%d := Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one (hm.add_left_cancel' a)
  exact (Nat.mod_add_div i d).symm.trans
    ((congrArg₂ (·+·) hv (congrArg (d*·) he)).trans (Nat.mod_add_div j d))

lemma count_empty (hc : a.Coprime b) (hd : ¬ d.Coprime b) (m : ℕ) :
    multiples m a b (d^2) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  have hx := (dvd_pow_self d (by decide : 2 ≠ 0)).trans (mem_filter.mp hi).2
  exact hd (Nat.Coprime.coprime_dvd_left hx ((Nat.coprime_add_mul_right_left a b i).mpr hc))


end

end Steps.Sieve
