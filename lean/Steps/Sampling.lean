import Steps.DilatedClasses

/-! Sampling a profile at integer lengths. -/

namespace Steps.Slope.Race

open Nat Finset Filter MeasureTheory
open scoped Classical Topology ENNReal

lemma cut_size {b r j p : ℕ} {x : ℝ} (hb : 0 < b) (hj : 0 < j) (hx : 1 ≤ x)
    (hp : p ∈ primes b r j (smoothCut b j x)) :
    Real.log p ≤ (Real.log b+2) * Real.sqrt x := by
  obtain ⟨hp,hl,_⟩ := mem_primes.mp hp
  have hv : (p:ℝ) ≤ ((j*p:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left p hj
  have hu := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < p)
    (hv.trans ((in_cut hj hx).mp hl))
  rw [Real.log_mul (by positivity) (by positivity)] at hu
  have hs : 1 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt x)
  rw [Real.log_sqrt (by linarith)] at h
  linarith only [hu,h,mul_le_mul_of_nonneg_left hs (Real.log_natCast_nonneg b)]

lemma cut_mass {b r j : ℕ} {x : ℝ} (hb : 0 < b) (hj : 0 < j) (hx : 1 ≤ x) :
    |theta b r j ⌊x⌋₊ - mass (primes b r j (smoothCut b j x))| ≤
      (Real.log b+2) * Real.sqrt x := by
  let s := primes b r j (smoothCut b j x)
  let u := primes b r j (b*⌊x⌋₊/j)
  let M := (Real.log b+2) * Real.sqrt x
  have hM : 0 ≤ M := mul_nonneg (by linarith [Real.log_natCast_nonneg b]) (Real.sqrt_nonneg x)
  have hs : u ⊆ s := cut_inclusion hj hx
  have he : mass (s \ u) + mass u = mass s := sum_sdiff hs
  have ht : (s \ u).card ≤ 1 := cut_count hb hj hx
  have hh : mass (s \ u) ≤ (s \ u).card • M :=
    Finset.sum_le_card_nsmul _ _ _ (fun _ hp =>
      cut_size hb hj hx (mem_sdiff.mp hp).1)
  rw [nsmul_eq_mul] at hh
  have hu : ((s \ u).card:ℝ) * M ≤ M := mul_le_of_le_one_left hM (by exact_mod_cast ht)
  change |mass u - mass s| ≤ M
  rw [abs_of_nonpos (sub_nonpos.mpr (mass_mono hs))]
  linarith only [hu,hh,he]

noncomputable def slotRate (b j : ℕ) : ℝ := ((b:ℝ)/j)/phi b

noncomputable def mark (b r : ℕ) : ℝ := Real.log ((r:ℝ)/b)

/-- Analytic interface for a single prime sum at scale b/j. -/
def Profile (b r j : ℕ) (f : ℝ → ℝ) : Prop :=
  Regular f ∧
  (∀ x : ℝ, j ≠ r ∨ x ≠ mark b r → Calm f x) ∧
  (j = r → Dip f (mark b r)) ∧
  ∃ C : ℝ, ∀ y : ℝ, 2 ≤ ⌊Real.exp y⌋₊ →
    |(mass (primes b r j (smoothCut b j (Real.exp y))) - slotRate b j * Real.exp y) /
      Real.sqrt (Real.exp y) - f y| ≤ C

def Signals (B : Finset ℕ) : Prop :=
  ∀ b ∈ B, ∀ r ∈ units b, ∀ j ∈ units b, ∃ f : ℝ → ℝ, Profile b r j f

lemma sampled {b r j : ℕ} {f : ℝ → ℝ} (hb : 0 < b) (hj : 0 < j) (hf : Profile b r j f) :
    Follows (slotRate b j) (theta b r j) f := by
  obtain ⟨C,hC⟩ := hf.2.2.2
  refine ⟨Real.log b + 2 + C,fun y hy => ?_⟩
  have hy' := (Nat.one_le_floor_iff _).mp (show 1 ≤ ⌊Real.exp y⌋₊ by omega)
  have h := hC y hy
  have hd := (div_le_iff₀ (by positivity : 0 < Real.sqrt (Real.exp y))).mpr
    (cut_mass (r := r) hb hj hy')
  rw [← abs_of_nonneg (Real.sqrt_nonneg (Real.exp y)),← abs_div] at hd
  unfold residual
  refine le_trans (abs_sub_le _ _ _) (_root_.add_le_add ?_ h)
  rw [← sub_div,sub_sub_sub_cancel_right]
  exact hd

end Steps.Slope.Race
