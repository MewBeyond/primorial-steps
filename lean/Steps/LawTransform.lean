import Steps.LawLaplace

/-! Transform of the difference between the normalized sum and its residue. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

open Steps.Contour

lemma damp_phase (x a v u : ℝ) :
    (↑(x * Real.exp (-a*u)):ℂ) * wave (-v*u) =
      x * exp (-ray a v*u) := by
  rw [ofReal_mul,ofReal_exp,wave,mul_assoc,← exp_add,ray]
  push_cast
  ring_nf

variable {f : ℕ → ℝ} {C : ℝ}

lemma signal_integral (hf : ∀ n, 0 ≤ f n) (hc : 0 ≤ C)
    (hu : ∀ n, partialSum f n ≤ C*n) (d : ℝ) {a : ℝ} (ha : 0 < a) (v : ℝ) :
    signal (damp (discrepancy f d) a) v =
      LSeries (fun n => (f n:ℂ)) (1+ray a v)/(1+ray a v) - d/ray a v := by
  have h : 0 < (ray a v).re := by simpa
  have hz : 1+ray a v ≠ 0 := re_ne (by simp; linarith)
  have he := integrableOn_exp_mul_complex_Ioi (a:=-ray a v) (by simpa) 0
  rw [log_laplace hf hu h,mul_div_cancel_left₀ _ hz]
  have hd : ((d:ℂ)/ray a v) = ∫ u in Set.Ioi (0:ℝ), (d:ℂ)*exp (-ray a v*u) := by
    rw [integral_const_mul,integral_exp_mul_complex_Ioi (by simpa)]
    simp [div_eq_mul_inv]
  rw [hd,← integral_sub (profile_int hf hc hu h) (he.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu'
  rw [damp,damp_phase,discrepancy,if_pos (show 0 < u from hu'),ofReal_sub,sub_mul]

def RegularAtOne (f : ℕ → ℝ) (d : ℝ) :=
  ∃ F : ℂ → ℂ, ContinuousOn F {z | 1 ≤ z.re} ∧
    ∀ z : ℂ, 1 < z.re → F z = LSeries (fun n => (f n:ℂ)) z - d/(z-1)

theorem has_boundary (hf : ∀ n, 0 ≤ f n) (hc : 0 ≤ C)
    (hu : ∀ n, partialSum f n ≤ C*n) {d : ℝ} (hr : RegularAtOne f d) :
    Boundary (discrepancy f d) := by
  obtain ⟨F,hF,hf'⟩ := hr
  let z : ℝ × ℝ → ℂ := fun p => 1+ray (max p.1 0) p.2
  have h1 (p) : 1 ≤ (z p).re := by simp [z]
  have hz : Continuous z := by unfold z ray; fun_prop
  have hG : Continuous (F ∘ z) := hF.comp_continuous hz (fun p => h1 p)
  have hn (p) : z p ≠ 0 := re_ne (zero_lt_one.trans_le (h1 p))
  refine ⟨fun a v => (F (z (a,v))-d)/z (a,v),
    (hG.sub continuous_const).div hz hn,?_⟩
  intro a ha
  funext v
  have hp : 0 < (ray a v).re := by simpa
  have hs : 1 < (1+ray a v).re := by simpa
  have hz' : 1+ray a v ≠ 0 := re_ne (zero_lt_one.trans hs)
  have hv := re_ne hp
  rw [signal_integral hf hc hu d ha v]
  simp only [z,max_eq_left ha.le,hf' _ hs,add_sub_cancel_left]
  field_simp
  ring

end

end Steps.PrimeLaw
