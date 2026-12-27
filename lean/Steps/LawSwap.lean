import Steps.LawDamp

/-! Fourier representation of a smoothed one-sided integral. -/

namespace Steps.PrimeLaw

open Filter Topology MeasureTheory Complex
open scoped Classical BigOperators

noncomputable section

def packet (D : ℝ → ℝ) (c x u t : ℝ) :=
  (D u : ℂ)*((1-(t:ℂ))*wave (t*(c*(x-u))))

def signal (D : ℝ → ℝ) (v : ℝ) := ∫ u in Set.Ioi (0:ℝ), (D u:ℂ)*wave (-v*u)

def spectral (A : ℝ → ℂ) (c x : ℝ) :=
  ∫ t in Set.Ioc (0:ℝ) 1, (1-(t:ℂ))*wave (t*(c*x))*A (c*t)

variable {D : ℝ → ℝ}

lemma packet_int (hm : Measurable D) (hi : IntegrableOn D (Set.Ioi 0)) (c x : ℝ) :
    Integrable (Function.uncurry (packet D c x)) ((volume.restrict (Set.Ioi 0)).prod
      (volume.restrict (Set.Ioc 0 1))) := by
  have h : Continuous (fun t : ℝ => 1-(t:ℂ)) := by fun_prop
  have ht := h.integrableOn_Icc (a:=0) (b:=1) (μ:=volume) |>.mono_set Set.Ioc_subset_Icc_self
  have hg : Continuous (fun p : ℝ × ℝ => (1-(p.2:ℂ))*wave (p.2*(c*(x-p.1)))) := by fun_prop
  refine (hi.norm.mul_prod ht.norm).mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact ((Complex.measurable_ofReal.comp (hm.comp measurable_fst)).mul
      hg.measurable).aestronglyMeasurable
  simp only [Function.uncurry,packet,norm_mul,Complex.norm_real,norm_wave,mul_one,le_refl]

lemma packet_left (D : ℝ → ℝ) (c x u : ℝ) :
    (∫ t in Set.Ioc (0:ℝ) 1, packet D c x u t).re = D u*bump (c*(x-u)) := by
  unfold packet
  rw [integral_const_mul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,bump,half]

lemma packet_right (D : ℝ → ℝ) (c x t : ℝ) :
    (∫ u in Set.Ioi (0:ℝ), packet D c x u t) =
      (1-(t:ℂ))*wave (t*(c*x))*signal D (c*t) := by
  rw [signal,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only [packet]
  rw [show t*(c*(x-u)) = t*(c*x) + -(c*t)*u by ring,wave_add]
  ring

lemma swap_packet (hm : Measurable D) (hi : IntegrableOn D (Set.Ioi 0)) (c x : ℝ) :
    blurAt D c x = (spectral (signal D) c x).re := by
  have hp := packet_int hm hi c x
  have hf := integral_integral_swap (f:=packet D c x) hp
  simp_rw [packet_right] at hf
  change _ = (∫ t in Set.Ioc (0:ℝ) 1, (1-(t:ℂ))*wave (t*(c*x))*signal D (c*t)).re
  rw [← hf]
  refine Eq.trans ?_ (reCLM.integral_comp_comm hp.integral_prod_left)
  exact integral_congr_ae (Eventually.of_forall fun u => (packet_left D c x u).symm)

end

end Steps.PrimeLaw
