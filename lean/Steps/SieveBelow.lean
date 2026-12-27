import Steps.SieveTheorem

/-! Exact conversion between index counts and counts in a positive interval. -/

namespace Steps.Sieve

open Finset Filter ArithmeticFunction
open scoped Classical BigOperators

noncomputable section

open Topology
variable {X m a b n : ℕ} {α β δ C : ℝ}

def belowSet (X a b : ℕ) :=
  (Icc 1 X).filter fun n => n ≡ a [MOD b] ∧ Squarefree n

def below (X a b : ℕ) := (belowSet X a b).card

def len (X a b : ℕ) := (X-a)/b+1

lemma top_len (hX : a ≤ X) : top (len X a b) a b ≤ X := by
  unfold top len
  rw [Nat.add_sub_cancel]
  have := Nat.div_mul_le_self (X-a) b
  omega

lemma last_len (hb : 0 < b) : X < a+len X a b*b := by
  have hh : X-a < len X a b*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  omega

lemma modEq_lower (hn : 0 < n) (h : a ≤ b) (he : n ≡ a [MOD b]) : a ≤ n := by
  by_contra! hv
  have hd := (Nat.modEq_iff_dvd' hv.le).mp he
  have := Nat.le_of_dvd (by omega : 0 < a-n) hd
  omega

lemma class_point (hn : 0 < n) (h : a ≤ b) (he : n ≡ a [MOD b]) :
    ∃ i : ℕ, a+i*b = n := by
  have hv := modEq_lower hn h he
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' hv).mp he.symm
  exact ⟨i,by rw [mul_comm i,← hi,Nat.add_sub_of_le hv]⟩

lemma below_eq (X : ℕ) (ha : 0 < a) (h : a ≤ b) (hx : a ≤ X) :
    below X a b = number (len X a b) a b := by
  have hb := ha.trans_le h
  symm
  unfold number below belowSet
  refine card_bij (fun i _ => a+i*b) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.trans_le (Nat.le_add_right _ _),
      (term_le (a:=a) (b:=b) (mem_range.mp hi)).trans (top_len hx)⟩,?_,hf⟩
    exact Nat.add_mul_mod_self_right a i b
  · intro i hi j hj he
    exact Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel he)
  intro n hn
  obtain ⟨hn,he,hf⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  obtain ⟨i,rfl⟩ := class_point hl h he
  refine ⟨i,mem_filter.mpr ⟨mem_range.mpr ?_,hf⟩,rfl⟩
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left (hu.trans_lt (last_len hb)))

lemma compare_len (ha : 0 < a) (h : a ≤ b) (hx : b ≤ X) :
    let m := len X a b
    |(m:ℝ)-(X:ℝ)/b| ≤ 1 ∧ (X:ℝ)/b ≤ 2*(m:ℝ) ∧ (m:ℝ) ≤ 2*((X:ℝ)/b) := by
  let m := len X a b
  have hb := ha.trans_le h
  have hm : 1 ≤ m := Nat.succ_pos _
  have hl : X/b ≤ m := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    rw [Nat.succ_mul]
    have hu : X < a+m*b := last_len hb
    omega
  have hu : m ≤ X/b+1 := Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) _
  have he := floor_error hb hl hu
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : (1:ℝ) ≤ (X:ℝ)/b :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast hx)
  exact ⟨he,by change (X:ℝ)/b ≤ 2*(m:ℝ);linarith [(abs_le.mp he).1],
    by change (m:ℝ) ≤ 2*((X:ℝ)/b);linarith [(abs_le.mp he).2]⟩


end

end Steps.Sieve
