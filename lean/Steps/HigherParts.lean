import Steps.TreeMove

/-! Simultaneous lower estimates for perfect powers and both kinds of full parts. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing

lemma split_pair {D k x : ℕ} (hk : 0 < k) (h : D^k ∣ pair x) :
    ∃ a b : ℕ, D = a*b ∧ a^k ∣ x ∧ b^k ∣ x+1 := by
  have hc : x.Coprime (x+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
  refine ⟨Nat.gcd D x,Nat.gcd D (x+1),?_,?_,?_⟩
  · exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr
      ((dvd_pow_self D hk.ne').trans h)).symm
  · have h₁ := (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right D x) hc).pow_left k
    exact h₁.dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_left ..) k).trans h)
  have h₂ := (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right D (x+1)) hc.symm).pow_left k
  exact h₂.dvd_of_dvd_mul_left ((pow_dvd_pow_of_dvd (Nat.gcd_dvd_left ..) k).trans h)

def EndGain (m k u v : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ T : ℕ, ∃ x a b : ℕ, T < x ∧ a^k ∣ x ∧ b^k ∣ x+1 ∧
    Grid.gain c x*(x:ℝ)^u ≤ (((a:ℝ)*b)^k)^v ∧
    (a*b)^k ≤ parts m k x ∧ parts m k x ≤ part k (form m x 1)

theorem parts_gain {m k u v : ℕ} (hm : 2 ≤ m) (hk : 0 < k)
    (h : Stream k u v pair (fun _ => True)) : EndGain m k u v := by
  obtain ⟨c,hc,hh⟩ := h.enhance
  refine ⟨c,hc,fun T => ?_⟩
  obtain ⟨x,D,hx,_,_,hd,hg⟩ := hh T
  obtain ⟨a,b,rfl,ha,hb⟩ := split_pair hk hd
  have hp : 0 < x := by omega
  exact ⟨x,a,b,hx,ha,hb,by rwa [Nat.cast_mul] at hg,pair_lower hp hm ha hb,parts_le _ _ hp⟩

theorem higher {m k r l : ℕ} (n : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hl : 0 < l) (hk : 3 ≤ k) (he : k = r*l) :
    let z := Lifting.index k n ((r-1)*(k-1))
    EndGain m k (z.1+k*marked r l k*z.2) (z.2*height r l k) :=
  parts_gain hm (by omega) (pair_stream n hr hl hk he)

theorem seven {m : ℕ} (hm : 2 ≤ m) : EndGain m 7 88453 75852 :=
  higher 1 hm (by decide : 2 ≤ 7) (by decide : 0 < 1) (by decide) rfl

theorem nine {m : ℕ} (hm : 2 ≤ m) : EndGain m 9 230833 205200 :=
  higher 1 hm (by decide : 2 ≤ 3) (by decide : 0 < 3) (by decide) rfl

end Steps.Tree
