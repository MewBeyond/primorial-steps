import Steps.SpacingCost

/-! Fixed-length progression bounds uniform over any stream of consecutive pairs. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing

def Saving (m k : ℕ) (f : ℕ → ℕ → ℕ) (e v : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ T : ℕ, ∃ N d : ℕ, 0 < N ∧ 0 < d ∧ T < top m N d ∧
    Progression k m N d ∧
    Grid.gain c (top m N d)*(f N d:ℝ)^(k*e+v) ≤ (top m N d:ℝ)^(k*e)

lemma row_height {m a b x D T k C L : ℕ} (ht : 0 < T)
    (ha : a ≤ x) (hb : b ≤ x) (hl : x ≤ top m a b)
    (hu : T*D^k ≤ C*x^L) (hd : 0 < D^k) :
    x ≤ top m (T^k*a) (T^k*b) ∧
      top m (T^k*a) (T^k*b) ≤ C^k*(m+1)*x^(L*k+1) ∧
      T^k*x ≤ top m (T^k*a) (T^k*b) := by
  rw [show top m (T^k*a) (T^k*b) = T^k*top m a b by unfold top;ring]
  have h₁ := Nat.mul_le_mul_left (T^k) hl
  refine ⟨(Nat.le_mul_of_pos_left x (pow_pos ht k)).trans h₁,?_,h₁⟩
  have h₂ : top m a b ≤ (m+1)*x := by
    unfold top
    rw [add_mul,one_mul,add_comm (m*x)]
    exact Nat.add_le_add ha (Nat.mul_le_mul (by omega) hb)
  have h₃ := (Nat.le_mul_of_pos_right _ hd).trans hu
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left h₃ k) h₂).trans_eq ?_
  rw [mul_pow,pow_succ,pow_mul];ring

theorem savings {m k L u v : ℕ} {f : ℕ → ℕ → ℕ}
    (hk : 0 < k) (h : Row m k f L) (hs : Stream k u v pair (fun _ => True)) :
    Saving m k f (L*v-u) v := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨B,H,_,hH⟩ := hs
  let R := 1+B*(L*k+1)
  let A := 2^(k*(L*v-u)+v)*(H*C^v)^k
  have hR : 0 < R := by unfold R;omega
  refine ⟨Real.log 2/(2*R),div_pos (Real.log_pos (by norm_num)) (by positivity),fun U => ?_⟩
  obtain ⟨n,⟨x,D,hx,_,ho,hd,hg⟩,hn⟩ :=
    (hH.and (eventually_ge_atTop (U+C^k*(m+1)+2*(A+1)))).exists
  have hv := hx.big
  obtain ⟨a,b,ha,hb,ha',hb',hl,hf,T,ht,h₁,hu⟩ := hC x D (by omega) hd
  obtain ⟨h₂,h₃,h₄⟩ := row_height ht ha' hb' hl hu (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero ho))
  have h₅ := hx.resize (by omega) (by omega) h₂ h₃
  refine ⟨T^k*a,T^k*b,by positivity,by positivity,by omega,fun i hi => ?_,?_⟩
  · rw [mul_left_comm i,← mul_add]
    exact h₁ i hi
  have h₆ := final_cost hk (rest_cost (by omega) hg hu) h₄ (hf (T^k))
  have hn' : 2*(A+1) ≤ n := by omega
  simpa only [Nat.cast_pow] using h₅.enlarge hR hn' h₆

end Steps.Tree
