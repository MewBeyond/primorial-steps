import Steps.CutThreshold

/-! The total amplification of errors is bounded in terms of the totient and radical. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

def Enough (b : ℕ) (B : ℝ) : Prop :=
  B * (b:ℝ) * rad b ≤ (b.totient:ℝ)^2

lemma overhead_full {b : ℕ} (hb : 0 < b) :
    overhead b.primeFactors = ((b:ℝ) / (b.totient:ℝ))^2 := by
  have h : (b.totient:ℝ) * (∏ p ∈ b.primeFactors, (p:ℝ)) =
      (b:ℝ) * ∏ p ∈ b.primeFactors, ((p:ℝ)-1) := by
    have h' := congrArg (Nat.cast (R:=ℝ)) (Nat.totient_mul_prod_primeFactors b)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod] at h'
    rw [h']
    exact congrArg (fun x : ℝ => (b:ℝ)*x)
      (prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp),Nat.cast_one])
  have hn : 0 < ∏ p ∈ b.primeFactors, ((p:ℝ)-1) :=
    prod_pos fun p hp => sub_pos.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
  have ht : 0 < (b.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hb
  simp only [overhead,surcharge,Finset.prod_pow,prod_div_distrib]
  congr 1
  rw [div_eq_div_iff hn.ne' ht.ne',mul_comm _ (b.totient:ℝ)]
  exact h

lemma overhead_mono {b : ℕ} {S : Finset ℕ} (hs : S ⊆ b.primeFactors) :
    overhead S ≤ overhead b.primeFactors := by
  have hm : S = b.primeFactors.filter fun p => p ∈ S := by
    ext p
    exact ⟨fun hp => mem_filter.mpr ⟨hs hp,hp⟩,fun hp => (mem_filter.mp hp).2⟩
  unfold overhead
  conv_lhs => rw [hm,prod_filter]
  apply Finset.prod_le_prod
  · intro p _
    split
    · exact sq_nonneg _
    exact zero_le_one
  · intro p hp
    split
    · exact le_rfl
    exact surcharge_ge (Nat.prime_of_mem_primeFactors hp)

lemma price_bound {b : ℕ} (hb : 0 < b) {B : ℝ} (hB : 0 ≤ B) (he : Enough b B)
    {S : Finset ℕ} (hs : S ⊆ b.primeFactors) {X : ℕ} (hd : radicalOf S * X = b) :
    B * overhead S ≤ (X:ℝ) := by
  have hr : radicalOf S ≤ rad b :=
    Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ (fun i => i) hs)
  have ht : 0 < (b.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hb
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have h0 : 0 < (radicalOf S:ℝ) := by
    exact_mod_cast Nat.pos_of_mul_pos_right (show 0 < radicalOf S * X from hd.symm ▸ hb)
  apply le_of_mul_le_mul_left _ h0
  calc
    _ ≤ (rad b:ℝ) * (B * overhead b.primeFactors) :=
      mul_le_mul (Nat.cast_le.mpr hr)
        (mul_le_mul_of_nonneg_left (overhead_mono hs) hB)
        (mul_nonneg hB (zero_le_one.trans (overhead_ge (fun p hp =>
          Nat.prime_of_mem_primeFactors (hs hp))))) (by positivity)
    _ ≤ (b:ℝ) := by
      rw [overhead_full hb,div_pow]
      have hv := mul_le_mul_of_nonneg_right (show B * (b:ℝ) * rad b ≤ (b.totient:ℝ)^2
        from he) hb'.le
      field_simp
      nlinarith only [hv,show B * (b:ℝ) * rad b ≤ (b.totient:ℝ)^2 from he]
    _ = (radicalOf S:ℝ) * X := by exact_mod_cast hd.symm

end

end Steps.Inverse
