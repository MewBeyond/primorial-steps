import Steps.Quartet

/-! Algebra of the rough residual filter in the large-coefficient test. -/

namespace Steps.Quartet

open Nat

def QR (p a : ℕ) : Prop := ∃ b : ℕ, b^2 ≡ a [MOD p]

def Rough (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → 257 < p

lemma residue_inversion {p t : ℕ} (hp : p.Prime) (ht : ¬p ∣ t) :
    ∃ x : ℕ, x*t ≡ 1 [MOD p] := by
  let f : Fin p → Fin p := fun i => ⟨i.val*t % p, Nat.mod_lt _ hp.pos⟩
  have hinj : Function.Injective f := by
    intro a b he
    have hd : a.val*t ≡ b.val*t [MOD p] := congrArg Fin.val he
    have hm := Nat.ModEq.cancel_right_of_coprime
      (hp.coprime_iff_not_dvd.mpr ht).gcd_eq_one hd
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hm
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨1,hp.one_lt⟩
  exact ⟨x.val, (congrArg Fin.val hx).trans (Nat.mod_eq_of_lt hp.one_lt).symm⟩

theorem residue_match {p A t : ℕ} (hp : p.Prime) (ht : ¬p ∣ t) :
    QR p (A*t^2) ↔ QR p A := by
  obtain ⟨u,hu⟩ := residue_inversion hp ht
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨u*b, ?_⟩
    rw [mul_pow]
    have hh := (Nat.ModEq.refl (n := p) (u^2)).mul hb
    rw [show u^2*(A*t^2) = A*(u*t)^2 by ring] at hh
    exact hh.trans (by simpa using (Nat.ModEq.refl A).mul (hu.pow 2))
  · rintro ⟨b,hb⟩
    exact ⟨b*t,by rw [mul_pow]; exact hb.mul (Nat.ModEq.refl _)⟩

theorem lookup_complete {n : ℕ} (h : Full 2 n) (hn : Rough n) :
    (∃ s : ℕ, n = s^3) ∨
    ∃ s r : ℕ, Rough s ∧ 0 < s ∧ 258 ≤ r ∧ s^3*258^2 ≤ n ∧ n = s^3*r^2 ∧
      ∀ p : ℕ, p.Prime → p ≤ 257 → (QR p n ↔ QR p s) := by
  obtain ⟨s,t,hs,ht,he⟩ := decompose h.1
  have hc : Clean 1 (s*t^2) := by
    rw [clean_iff (show Full 2 1 from ⟨by decide,
      fun _ hp hh => (hp.not_dvd_one hh).elim⟩), one_mul, ← he]
    exact h
  have hd := (coefficient_test hs ht).mp hc
  rw [Nat.gcd_one_right, Nat.div_one] at hd
  obtain ⟨r,hr⟩ := hd
  have hrp := Nat.pos_of_mul_pos_left (hr ▸ ht : 0 < s*r)
  have hx : n = s^3*r^2 := by rw [he,hr]; ring
  by_cases hu : r = 1
  · exact .inl ⟨s, by simpa [hu] using hx⟩
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hu
  have htn : t ∣ n := he.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self t (by decide : 2 ≠ 0)) _
  have hrn : r ∣ n := dvd_trans (show r ∣ t from ⟨s, hr.trans (mul_comm _ _)⟩) htn
  have hl : 258 ≤ r := (hn q hq (dvd_trans hqd hrn)).trans_le (Nat.le_of_dvd hrp hqd)
  have hsn : s ∣ n := he.symm ▸ dvd_mul_right _ _
  refine .inr ⟨s, r, fun p hp hv => hn p hp (dvd_trans hv hsn), hs.1, hl, ?_, hx, ?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)).trans_eq hx.symm
  intro p hp hv
  have ht' : ¬ p ∣ t := fun hd => hv.not_gt (hn p hp (dvd_trans hd htn))
  rw [he]
  exact residue_match hp ht'

end Steps.Quartet
