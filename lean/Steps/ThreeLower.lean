import Steps.Projection

/-! Loss removal is shared by all three quantities. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma Restriction.bound {m k u v : ℕ} {f : ℕ → ℕ → ℕ}
    (hm : 2 ≤ m) (hk : 2 ≤ k) (h : Pack.IntegerFamily)
    (h₁ : 0 < u → Restriction m k f u v) : Below m k f u v := by
  intro p q hp R _
  have hu : 0 < u := Nat.pos_of_mul_pos_left (by omega : 0 < q*u)
  let t := k^2*q+1
  obtain ⟨C,_,hC⟩ := h.profiles hm (by unfold t;omega : 1 ≤ t)
  refine ⟨C^(k^2*q) * R^(v*t)+1,?_⟩
  intro N d hn hd hx hr
  have hX := hn.trans_le (n_le m N d)
  obtain ⟨j,hj,hl⟩ := h₁ hu N d hn hd
  have hg := (three_scales hm hk hn hd hC hr).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl t))
  rw [hj,add_mul,pow_add,mul_pow C,mul_pow (_^j),← pow_mul _ j,← pow_mul (f N d),
    mul_comm (_^(j*t)) ((f N d)^(v*t)),← mul_assoc (_*_ ) ((f N d)^(v*t))] at hg
  have hv := Nat.le_of_mul_le_mul_right hg (by positivity)
  by_contra! he
  have hh := eventual_size hX hv hp (by unfold t;omega) he
  omega

theorem three_lower {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (h : Pack.IntegerFamily) :
    Below m k difference (num m k) (width m k) ∧
    Below m k start (rev m k) (finish (rev m k) k) ∧
    Below m k Nat.gcd (common m k) (finish (common m k) k) :=
  ⟨Restriction.bound hm hk h (fun _ => project_d),Restriction.bound hm hk h (project_n hm),
    Restriction.bound hm hk h (project_g hm)⟩

lemma matched_difference {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (h : Matched k) : Improves m k difference (num m k) (width m k) := by
  intro B hB
  obtain ⟨N,d,hn,hd,hr,hh⟩ := fast_matched (by omega : 2 ≤ m) hk h B hB
  refine ⟨N,d,hB.trans_le hn,hd,hn.trans (n_le m N d),hr,?_⟩
  rw [difference,width,max_eq_left (den_lower hm hk)]
  exact hh.trans (Nat.pow_le_pow_left (n_le _ _ _) _)

end Steps.Spacing
