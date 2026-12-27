import Steps.LineGcd

/-! Combine each high-order zero with its separate simple zero. -/

namespace Steps.Spacing.Mark

open Nat
open scoped Classical

lemma cyc_charge {a b c t : ℤ} {n r k : ℕ} (he : a+b+c=0) (hb : b ≠ 0)
    (ht : t ∣ b-c) (hc : Cap t a 2) (hn : n=2*r+1) (hk : k=2*n+1) :
    t*a^k ∣ 2^k*cyc a b c n := by
  apply (hc.pow k).merge
  · rw [hn]
    exact ht.trans (cyc_odd _ _ _ _)
  rw [hk]
  exact cyc_power he hb n

lemma marked_gcd {u v a b c U V n : ℕ} (h : Lines u v a b c) (hc : u.Coprime v)
    (h₁ : cyc (a:ℤ) b (-c) n=U) (h₂ : cyc (-(c:ℤ)) a b n= -V) :
    U.gcd V ∣ allowance n := by
  obtain ⟨he,_⟩ := h.signed
  obtain ⟨ha,hb,hc',_⟩ := h.controls hc
  let g := U.gcd V
  have hu : (g:ℤ) ∣ cyc (a:ℤ) b (-c) n := by
    rw [h₁]
    exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hv : (g:ℤ) ∣ cyc (-(c:ℤ)) a b n := by
    rw [h₂]
    exact dvd_neg.mpr (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _))
  have hw : (g:ℤ) ∣ cyc (b:ℤ) (-c) a n := by
    have hh := cyc_sum he n
    exact (dvd_add_right hu).mp ((dvd_add_left hv).mp (by rw [hh];exact dvd_zero _))
  simpa only [Int.natAbs_natCast] using cyclic_gcd he ha hb hc' hu hw hv

lemma marked_charge {u v a b c U V n r k : ℕ}
    (h : Lines u v a b c) (hc : u.Coprime v) (hv : 0 < v) (hu : 4*v ≤ u)
    (h₁ : cyc (a:ℤ) b (-c) n=U) (h₂ : cyc (-(c:ℤ)) a b n= -V)
    (hl : V < U) (hn : n=2*r+1) (hk : k=2*n+1) :
    u*v*(u-v)*(a*b*c)^k ∣ 8^k*(U*V*(U-V)) := by
  obtain ⟨he,_,_,hd,hd',hd''⟩ := h.signed
  obtain ⟨_,_,_,ha,hb,hc'⟩ := h.controls hc
  obtain ⟨h₃,h₄,h₅⟩ := h
  have h₆ : cyc (b:ℤ) (-c) a n= -((U-V:ℕ):ℤ) := by
    have := cyc_sum he n
    omega
  have sa := cyc_charge he (by omega) (show ((u-v:ℕ):ℤ) ∣ b-(-c:ℤ) by rw [hd'];exact dvd_mul_left _ _) ha hn hk
  have sb := cyc_charge (a := b) (b := -c) (c := a) (by omega) (by omega)
    (show (u:ℤ) ∣ -c-a by rw [hd''];exact dvd_neg.mpr (dvd_mul_left _ _)) hb hn hk
  have sc := cyc_charge (a := -c) (b := a) (c := b) (by omega) (by omega)
    (show (v:ℤ) ∣ a-b by rw [hd];exact dvd_mul_left _ _) hc' hn hk
  rw [h₁] at sa
  rw [h₆] at sb
  rw [h₂] at sc
  have hh := Int.natAbs_dvd_natAbs.mpr (mul_dvd_mul (mul_dvd_mul sa sb) sc)
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast,
    show (2:ℤ).natAbs=2 by decide] at hh
  rw [show 8^k=(2*2*2)^k by rfl]
  simp only [mul_pow]
  convert hh using 1 <;> ring

end Steps.Spacing.Mark
