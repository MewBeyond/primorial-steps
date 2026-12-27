import Steps.MinimumLog

/-! The fixed-modulus root estimate is used only in the forward direction. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope Steps.Slope.Race

def EstimateAt (τ : Line) (b : ℕ) :=
  ∀ α : ℝ, τ.val < α → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r.Coprime b →
    |phi b * mass (primes b r 1 n) - n| ≤ (n : ℝ)^α

abbrev RootEstimate (b : ℕ) := EstimateAt mid b

variable {τ : Line}

lemma root_law {b : ℕ} (h : EstimateAt τ b) : Law b := by
  intro ε hε
  obtain ⟨β,hβ,hb⟩ := exists_between τ.property.2
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply eventually_atTop.1
  filter_upwards [ht.eventually (gt_mem_nhds hε),h β hβ,
    eventually_gt_atTop (0 : ℕ)] with n h₀ h₁ hn r hr
  refine (h₁ r hr).trans ?_
  rw [show β = -(1-β)+1 by ring,Real.rpow_add_one (by positivity : (n : ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_right (le_of_lt h₀) (by positivity)

lemma root_cost {b : ℕ} (hb : 0 < b) (h : EstimateAt τ b) {α : ℝ} (hα : τ.val < α) :
    ∀ᶠ m : ℕ in atTop, ∀ r ∈ units b,
      |Real.log (cost m r b : ℝ) - rate b * m| ≤ ((b : ℝ)*m)^α + 1 := by
  have ht := τ.property.1
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h _ hα)
  filter_upwards [eventually_ge_atTop (N+1)] with m hm r hr
  have hδ (j : ℕ) (hj : j ∈ units b) :
      |phi b * theta b r j m - (b : ℝ)/j*m| ≤ ((b : ℝ)*m)^α + 1 := by
    obtain ⟨h0,h1,_⟩ := mem_units.mp hj
    have hv : m ≤ b*m/j :=
      (Nat.le_div_iff_mul_le h0).mpr (by rw [mul_comm b]; exact Nat.mul_le_mul_left m h1)
    have he : (↑(b*m/j) : ℝ) ≤ (b : ℝ)/j*m := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (j : ℝ))]
      exact_mod_cast Nat.div_mul_le_self (b*m) j
    have hf : (b : ℝ)/j*m ≤ (↑(b*m/j) : ℝ)+1 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (j : ℝ))]
      have hx : b*m ≤ (b*m/j+1)*j := by
        rw [add_mul,one_mul,mul_comm (b*m/j)]
        have := Nat.div_add_mod (b*m) j
        have := Nat.mod_lt (b*m) h0
        omega
      exact_mod_cast hx
    obtain ⟨u,hu,heq⟩ := reindex hb (mem_units.mp hr).2.2 hj
    have hp := (hN (b*m/j) (by omega) u hu).trans (Real.rpow_le_rpow (by positivity)
      (show (↑(b*m/j):ℝ) ≤ (b : ℝ)*m by exact_mod_cast Nat.div_le_self (b*m) j)
        (by linarith))
    rw [theta,heq]
    exact (abs_sub_le _ (↑(b*m/j):ℝ) _).trans
      (add_le_add hp (abs_le.mpr ⟨by linarith,by linarith⟩))
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hδ)
  rw [sum_sub_distrib,← mul_sum,rate_identity _ hb,← mul_sub,abs_mul,
      abs_of_pos (phi_pos hb),sum_const,nsmul_eq_mul,← split_log hr (by omega)] at hsum
  exact le_of_mul_le_mul_left hsum (phi_pos hb)

theorem score_as_cost {b : ℕ} (hb : 0 < b) (h : Law b) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≥ 2, ∃ r ∈ units b,
      normalized b m k = Real.log (cost m r b : ℝ) := by
  obtain ⟨v,ρ,ε,_,hc⟩ := any_set (A:={b}) ⟨b,hb,rfl⟩
    (fun c _ he => (show c = b from he).symm ▸ h)
  unfold Classification at hc
  filter_upwards [hc,eventually_ge_atTop (4*(b+1))] with m hm ht k hk
  obtain ⟨d,hd,he⟩ := (hm k hk false (by simp)).2.2
  obtain ⟨c,hw,r,hr,hrd⟩ := options_iff.mp hd.1
  have hcb : c = b := (candidate.mp (leader_mem.mp hw).1).2.2
  subst c
  have hh := (exact_minimum hb ht hk).unique he
  exact ⟨r,hr,by rw [normalized,hh,← hrd,log_cost_step hb hk]⟩

end

end Steps.Inverse
