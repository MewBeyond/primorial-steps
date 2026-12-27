import Steps.SignedResidue

/-! Lifting works with a composite base too. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial

variable {f : ℤ[X]} {b : ℤ} {m k : ℕ}

lemma raise_one {d : ℤ} (hm : 0 < m) (hd : (m:ℤ) ∣ d)
    (hr : d ∣ f.eval b) (hc : IsCoprime ((derivative f).eval b) (m:ℤ)) :
    ∃ x : ℤ, x ≡ b [ZMOD (m:ℤ)] ∧ d*(m:ℤ) ∣ f.eval x := by
  obtain ⟨u,hu⟩ := hr
  obtain ⟨t,_,ht⟩ := solve_linear hm hc (-u)
  have he : d*(m:ℤ) ∣ (d*t)^2 := by
    rw [mul_pow,sq d]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left d hd) _
  refine ⟨b+d*t,?_,Int.modEq_zero_iff_dvd.mp ((linearize f b he).trans ?_)⟩
  · simpa using (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd (t:ℤ))).add_left b
  rw [hu,show d*u+d*↑t*eval b (derivative f) =
    d*(u+eval b (derivative f)*t) by ring]
  simpa using (ht.add_left u).mul_left' (c := d)

lemma raise_all (hm : 0 < m) (hr : (m:ℤ) ∣ f.eval b)
    (hc : IsCoprime ((derivative f).eval b) (m:ℤ)) (hk : 1 ≤ k) :
    ∃ x : ℤ, x ≡ b [ZMOD (m:ℤ)] ∧ (m:ℤ)^k ∣ f.eval x := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨b,Int.ModEq.refl _,by rwa [pow_one]⟩
  | succ k hk ih =>
    obtain ⟨x,hx,hd⟩ := ih
    obtain ⟨y,hy,he⟩ := raise_one hm (dvd_pow_self _ (by omega : k ≠ 0)) hd
      (coprime_shift hc (respects _ hx.symm))
    exact ⟨y,hy.trans hx,by rwa [pow_succ]⟩

lemma lift_root (hm : 0 < m) (hr : (m:ℤ) ∣ f.eval b)
    (hc : IsCoprime ((derivative f).eval b) (m:ℤ)) (hk : 1 ≤ k) :
    ∃ x : ℕ, x < m^k ∧ x ≡ b [ZMOD (m:ℤ)] ∧ (m:ℤ)^k ∣ f.eval x := by
  obtain ⟨a,ha,hd⟩ := raise_all hm hr hc hk
  obtain ⟨x,hx,he⟩ := residue (pow_pos hm k) a
  rw [Nat.cast_pow] at he
  exact ⟨x,hx,(he.of_dvd (dvd_pow_self _ (by omega))).trans ha,
    Int.modEq_zero_iff_dvd.mp ((respects f he).trans (Int.modEq_zero_iff_dvd.mpr hd))⟩

end Steps.Grid
