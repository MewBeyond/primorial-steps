import Steps.Cap

/-! A common divisor of an output and a neighboring input is bounded. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

noncomputable def margin : ℕ → ℤ
  | 0 => 3
  | n+1 => (2*(n:ℤ)+1)*54*margin n

lemma margin_pos (n : ℕ) : 0 < margin n := by
  induction n with
  | zero => rw [margin];norm_num
  | succ n ih => rw [margin];positivity

lemma Cap.line {a b c : ℤ} (h : Cap b a 3) (he : a+b+c=0) :
    Cap b (a-b) 3 ∧ Cap b (b-c) 3 ∧ Cap b (c-a) 6 := by
  have h₁ : Cap b (a-b) 3 := by
    intro d hb hd
    exact h _ hb ((dvd_sub_left hb).mp hd)
  have h₂ : Cap b (b-c) 3 := by
    intro d hb hd
    apply h _ hb
    rw [show a=(b-c)-2*b by omega]
    exact dvd_sub hd (dvd_mul_of_dvd_right hb _)
  refine ⟨h₁,h₂,?_⟩
  intro d hb hd
  apply ((cap_id b 2).mul h) _ hb
  rw [show 2*a= -(c-a+b) by omega]
  exact dvd_neg.mpr (dvd_add hd hb)

lemma cap_disc {a b c : ℤ} (h : Cap b a 3) (he : a+b+c=0) :
    Cap b (disc a b c) 54 := by
  obtain ⟨h₁,h₂,h₃⟩ := h.line he
  exact (h₁.mul h₂).mul h₃

lemma cap_cyc {a b c : ℤ} (h : Cap b a 3) (he : a+b+c=0) (n : ℕ) :
    Cap b (cyc a b c n) (margin n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact h
  | one => exact ((cap_id b 2).mul (h.pow 3)).mul (h.line he).2.1
  | more n _ ih =>
    intro d hb hd
    rw [cyc] at hd
    have ht : d ∣ tri a b c :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _
    have hg := (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_pow ht (by decide : 2 ≠ 0)) _) _)).mp hd
    rw [margin,Nat.cast_succ]
    exact ((cap_neg _ _ |>.mul (cap_disc h he)).mul ih) d hb hg

lemma cap_all {a b c g : ℤ} {n : ℕ} (he : a+b+c=0)
    (h₁ : Cap b a 3) (h₂ : Cap c b 3) (h₃ : Cap a c 3)
    (ha : g ∣ cyc a b c n) (hb : g ∣ cyc b c a n) (hc : g ∣ cyc c a b n) :
    Cap g (tri a b c) (margin n*margin n*margin n) := by
  have hu := (cap_cyc h₁ he n).swap.of_left ha
  have hv := (cap_cyc h₂ (by omega) n).swap.of_left hb
  have hw := (cap_cyc h₃ (by omega) n).swap.of_left hc
  exact (hw.mul hu).mul hv

end Steps.Spacing.Mark
