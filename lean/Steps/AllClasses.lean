import Steps.AverageMoment

/-! Control all residue classes by a lower bound for the least one and an upper
    bound for the sum. No cancellation of prime oscillations is postulated. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope Steps.Slope.Race
open scoped ArithmeticFunction.vonMangoldt

lemma sum_piece (b j n : ℕ) : ∑ r ∈ units b, piece b r j n ≤ psi (n/j) := by
  unfold piece psi
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases hex : ∃ r ∈ units b, j*i ≡ r [MOD b]
  · obtain ⟨r,hr,he⟩ := hex
    rw [sum_eq_single_of_mem r hr (fun z hz hzr => if_neg (fun h =>
      hzr (eq_unit hz hr (h.symm.trans he)))),if_pos he]
  · push Not at hex
    rw [sum_eq_zero (fun r hr => if_neg (hex r hr))]
    exact ArithmeticFunction.vonMangoldt_nonneg

lemma sum_centered {b : ℕ} (hb : 0 < b) (n : ℕ) :
    ∑ r ∈ units b, centered b r n ≤ envelope b n := by
  have hp : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hf := (phi_pos hb).ne'
  have hm : (∑ _r ∈ units b, rate b / b * n) =
      ∑ j ∈ units b, (n : ℝ) / j := by
    rw [sum_const,nsmul_eq_mul,rate]
    change phi b * ((_ / phi b) / (b:ℝ) * n) = _
    calc
      _ = (∑ j ∈ units b, (b : ℝ)/j) / b * n := by field_simp
      _ = _ := by
        rw [sum_div,sum_mul]
        refine sum_congr rfl fun j _ => ?_
        field_simp
  simp only [centered,sum_sub_distrib,hm,amount,envelope,scaleSum]
  rw [sum_comm,sum_mul]
  exact sub_le_sub (sum_le_sum fun j _ => sum_piece b j n) (le_of_eq
    (sum_congr rfl fun j _ => by rw [inv_mul_eq_div]))

lemma individual_lower {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ)
    {b r n : ℕ} (hr : r ∈ units b) (hn : 4*(b+1) ≤ n/b) :
    -(rate b + loss κ b (n/b)) ≤ centered b r n := by
  have hb : 0 < b := (mem_units.mp hr).1.trans_le (mem_units.mp hr).2.1
  have hs := score_le hr hn (hk b (n/b)) (Nat.mul_div_le n b)
  have hu : (n : ℝ)/b ≤ (↑(n/b) : ℝ)+1 := by
    apply (div_le_iff₀ (by positivity : 0 < (b : ℝ))).mpr
    have hh : n ≤ (n/b+1)*b := by
      rw [add_mul,one_mul,mul_comm (n/b)]
      have := Nat.div_add_mod n b
      have := Nat.mod_lt n hb
      omega
    exact_mod_cast hh
  have hg := mul_le_mul_of_nonneg_left hu (rate_pos hb).le
  have hv : -difference κ b (n/b) ≤ loss κ b (n/b) := le_max_right _ _
  rw [difference] at hv
  rw [centered,div_mul_eq_mul_div, mul_div_assoc]
  linarith

variable {τ : Line}

lemma envelope_from_minimum {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ)
    {b : ℕ} (hb : 0 < b) (hd : Beyond τ (loss κ b)) : Beyond τ (envelope b) := by
  have h1 : Beyond τ (fun n => ∑ _r ∈ units b, (rate b + loss κ b (n/b))) :=
    Beyond.fin (fun _ _ => (beyond_const τ (rate b)).add (hd.down hb))
  apply envelope_moment
  apply h1.major
  filter_upwards [(div_limit hb).eventually (eventually_ge_atTop (4*(b+1)))] with n hn
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  refine max_le (sum_nonneg fun _ _ => add_nonneg (rate_pos hb).le (le_max_left _ _)) ?_
  rw [neg_le]
  rw [← sum_neg_distrib]
  exact le_trans (sum_le_sum fun r hr => individual_lower hk hr hn) (sum_centered hb n)

theorem classes_moment {κ : ℕ → ℕ → ℕ} (hk : OrderOK κ)
    {b : ℕ} (hb : 0 < b) (hd : Beyond τ (loss κ b)) :
    Beyond τ (fun n => ∑ r ∈ units b, ‖centered b r n‖) := by
  have h1 := envelope_from_minimum hk hb hd
  have h2 : Beyond τ (fun n => ∑ _r ∈ units b, 2 * (rate b + loss κ b (n/b))) :=
    Beyond.fin (fun _ _ => ((beyond_const τ (rate b)).add (hd.down hb)).scale 2)
  apply (h1.add h2).major
  filter_upwards [(div_limit hb).eventually (eventually_ge_atTop (4*(b+1)))] with n hn
  rw [Real.norm_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
  refine le_trans ?_ (add_le_add_right (sum_centered hb n) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  rw [Real.norm_eq_abs]
  have ht := individual_lower hk hr hn
  have hpos : 0 ≤ loss κ b (n/b) := le_max_left _ _
  have hrate := rate_pos hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end

end Steps.Inverse
