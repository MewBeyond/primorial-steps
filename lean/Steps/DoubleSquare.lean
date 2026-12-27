import Steps.ExtendGcd

/-! Duplication on the line with four marks. The fixed square classes
    suffice here since a bounded common divisor is allowed. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma two_conics (u v : ℕ) :
    ∃ A : ℕ, A^2+4*u*v*(u+v)*(u+4*v) = (u^2+2*u*v+4*v^2)^2 ∧
      A^2+4*(4*u*v*(u+v)*(u+4*v)) = (u^2+8*u*v+4*v^2)^2 := by
  have hh : ∃ A : ℕ, A^2+8*u^2*v^2=u^4+16*v^4 := by
    rcases le_total (u^2) (4*v^2) with h|h
    · refine ⟨4*v^2-u^2,?_⟩
      have ht := Nat.sub_add_cancel h
      nlinarith only [congrArg (fun z => z^2) ht,congrArg (fun z => z*u^2) ht]
    refine ⟨u^2-4*v^2,?_⟩
    have ht := Nat.sub_add_cancel h
    nlinarith only [congrArg (fun z => z^2) ht,congrArg (fun z => z*v^2) ht]
  obtain ⟨A,ha⟩ := hh
  exact ⟨A,by nlinarith only [ha],by nlinarith only [ha]⟩

lemma two_conics_coprime {u v U V : ℕ} (hc : u.Coprime v) (h6 : 6 ∣ v)
    (he : U+V = (u^2+2*u*v+4*v^2)^2) (hf : U+4*V = (u^2+8*u*v+4*v^2)^2) :
    U.Coprime V := by
  apply Nat.coprime_of_dvd
  intro p hp hU hV
  have h₁ := hp.dvd_of_dvd_pow (he ▸ Nat.dvd_add hU hV :
    p ∣ (u^2+2*u*v+4*v^2)^2)
  have h₂ := hp.dvd_of_dvd_pow (hf ▸ Nat.dvd_add hU (dvd_mul_of_dvd_right hV 4) :
    p ∣ (u^2+8*u*v+4*v^2)^2)
  have h₃ : p ∣ 6*u*v := (Nat.dvd_add_right h₁).mp (by
    rwa [show u^2+2*u*v+4*v^2+6*u*v=u^2+8*u*v+4*v^2 by ring])
  have hv : p ∣ v := by
    rcases hp.dvd_mul.mp h₃ with h|h
    · rcases hp.dvd_mul.mp h with ha|ha
      · exact ha.trans h6
      have hh := (Nat.dvd_add_right (Nat.dvd_add (dvd_pow ha (by decide : 2 ≠ 0))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 2) v))).mp h₁
      rcases hp.dvd_mul.mp hh with hb|hb
      · exact (hp.dvd_of_dvd_pow (show p ∣ 2^2 from hb)).trans
          ((by decide : 2 ∣ 6).trans h6)
      exact hp.dvd_of_dvd_pow hb
    exact h
  have hu := hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_of_dvd_right hv _)).mp
    ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hv (by decide : 2 ≠ 0)) _)).mp h₁))
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hu hv)

end Steps.Spacing
