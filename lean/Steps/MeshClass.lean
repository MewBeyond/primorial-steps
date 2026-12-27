import Steps.MeshFloors

/-! Pass from twists to differences of centered prime-power counts in progressions. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Sampling


open Steps.Slope Steps.Contour DirichletCharacter
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

lemma Beyond.sub_real {τ : Line} {f g : ℕ → ℝ} (hf : Beyond τ f) (hg : Beyond τ g) :
    Beyond τ (fun n => f n - g n) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

def apError (b r n : ℕ) := phi b * piece b r 1 n - n

variable {S : Set ℕ} {b j r : ℕ} {γ : ℝ} {s : ℕ → ℕ} {τ : Line}

lemma ap_sum [NeZero b] (hr : r.Coprime b) (n m : ℕ) :
    ‖apError b r n - apError b r m‖ ≤
      ∑ χ : DirichletCharacter ℂ b,
        ‖remainderAt (↗χ * ↗Λ) (residue χ) n - remainderAt (↗χ * ↗Λ) (residue χ) m‖ := by
  rw [apError,apError,← Complex.norm_real,Complex.ofReal_sub,class_identity hr n,
    class_identity hr m,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

lemma ap_motion (hb : b ∈ S) (hj : j ∈ units b) (hr : r.Coprime b)
    (h : Moves γ s) (hp : 0 < γ) (hu : γ ≤ 1) (ht : edge S - γ/16 ≤ τ.val) :
    Beyond τ (fun i => apError b r (dilate b j i) - apError b r (dilate b j (s i))) := by
  haveI : NeZero b := ⟨((mem_units.mp hj).1.trans_le (mem_units.mp hj).2.1).ne'⟩
  have hg := h.regular hp hu hj
  have hk : 1 ≤ 4*(b:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) b]
  have hh (χ : DirichletCharacter ℂ b) := (transport hk (by positivity) (by linarith)
    hg hb χ (τ:=τ) (by linarith)).norm
  exact (Beyond.fin (s:=univ) (fun χ _ => hh χ)).major
    (Eventually.of_forall fun _ => ap_sum hr _ _)


end

end Steps.Inverse
