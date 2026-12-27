import Steps.Values

/-! Keeping a fixed integer multiple for a varying gcd. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

def Cap (x y A : ℤ) : Prop := ∀ d : ℤ, d ∣ x → d ∣ y → d ∣ A

lemma cap_nat {x y A : ℤ} (h : Cap x y A) :
    x.natAbs.gcd y.natAbs ∣ A.natAbs := by
  let g := x.natAbs.gcd y.natAbs
  have hx : (g:ℤ) ∣ x := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast];exact Nat.gcd_dvd_left _ _)
  have hy : (g:ℤ) ∣ y := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast];exact Nat.gcd_dvd_right _ _)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (h _ hx hy)

lemma of_nat_cap {x y A : ℤ} (h : x.natAbs.gcd y.natAbs ∣ A.natAbs) : Cap x y A := by
  intro d hx hy
  exact Int.natAbs_dvd_natAbs.mp ((Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hx)
    (Int.natAbs_dvd_natAbs.mpr hy)).trans h)

lemma Cap.swap {x y A : ℤ} (h : Cap x y A) : Cap y x A :=
  fun _ ha hb => h _ hb ha

lemma Cap.mul {x y z A B : ℤ} (h : Cap x y A) (g : Cap x z B) : Cap x (y*z) (A*B) := by
  apply of_nat_cap
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul (cap_nat h) (cap_nat g))

lemma cap_id (x y : ℤ) : Cap x y y := fun _ _ h => h

lemma Cap.pow {x y A : ℤ} (h : Cap x y A) (n : ℕ) : Cap x (y^n) (A^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact cap_id _ _
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

lemma Cap.of_left {x y z A : ℤ} (h : Cap x y A) (hd : z ∣ x) :
    Cap z y A := fun _ ha hb => h _ (ha.trans hd) hb

lemma Cap.neg_left {x y A : ℤ} (h : Cap x y A) :
    Cap (-x) y A := h.of_left (neg_dvd.mpr (dvd_refl _))

lemma cap_neg (x y : ℤ) : Cap x (-y) y := fun _ _ h => dvd_neg.mp h

lemma Cap.descend {x y w A : ℤ} (h : Cap x y A) (hw : x ∣ y*w) : x ∣ A*w :=
  (h.mul (cap_id _ _)) x (dvd_refl _) hw

lemma Cap.merge {x y A z : ℤ} (h : Cap x y A) (hx : x ∣ z) (hy : y ∣ z) :
    x*y ∣ A*z := by
  obtain ⟨t,ht⟩ := hy
  rw [ht] at hx ⊢
  rw [mul_left_comm A y,mul_comm x]
  exact mul_dvd_mul (dvd_refl _) (h.descend hx)

end Steps.Spacing.Mark
