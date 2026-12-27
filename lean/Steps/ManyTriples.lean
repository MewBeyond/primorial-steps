import Steps.Transport

/-! Every power of k² gives a quantitative comparison. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma ThreeMarks.next {h k p e : ℕ} (hh : h ≤ 1) (hk : 3 ≤ k) (ho : 4-h ∣ k)
    (hm : ThreeMarks h k p e) : ThreeMarks h k (p+(2*k+2)*e) (k^2*e) := by
  obtain ⟨C,hC,hc⟩ := hm
  refine ⟨(2^k)^(p+(2*k+2)*e)*(C*(2^(k+1)*2^(k+1)*2)^e)^(k^2),
    by positivity,fun B hb => ?_⟩
  have hB : 0 < B := hb
  obtain ⟨u,v,D,hv,hu,hg,hw,hl,hd,ht⟩ := hc (256^k*(6*B*k)) (show 0 < _ by positivity)
  let R := u^2+v^2-h*u*v
  have he : h*u*v ≤ u^2+v^2 := by
    rcases (show h=0 ∨ h=1 by omega) with rfl|rfl <;> nlinarith
  have hs : Sector h u v R := ⟨hh,hv,hg,hw,Nat.sub_add_cancel he⟩
  obtain ⟨X,Y,hy,hx,hxy,hw',hm',h₁,h₂,h₃⟩ := powers_close hs hk ho hb hl
  have hr := (hs.reflect.resolve_right (by omega)).1
  have h₄ : Y^k < X^k := Nat.pow_lt_pow_left hx (by omega)
  have h₅ : 0 < Y^k := by positivity
  refine ⟨X^k,X^k-Y^k,X*Y*(D*R),by omega,by omega,gap_coprime hx hxy,hw',h₁,
    triple_power hx ?_, cost_rise ht h₂ hx h₃ hr⟩
  rw [mul_pow]
  exact (Nat.mul_dvd_mul hd (dvd_refl _)).trans hm'

theorem many_triples {h k : ℕ} (hh : h ≤ 1) (hk : 3 ≤ k) (ho : 4-h ∣ k)
    (n : ℕ) : ∃ p : ℕ, (k-1)*p+2=2*(k^2)^n ∧ ThreeMarks h k p ((k^2)^n) := by
  induction n with
  | zero => exact ⟨0,by simp,first_marks _ _⟩
  | succ n ih =>
    obtain ⟨p,he,hg⟩ := ih
    rw [_root_.pow_succ']
    refine ⟨_,?_,hg.next hh hk ho⟩
    have hv := congrArg (fun z => z*((2*k+2)*(k^2)^n))
      (Nat.sub_add_cancel (by omega : 1 ≤ k))
    nlinarith only [he,hv]

end Steps.Spacing
