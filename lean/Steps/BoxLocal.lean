import Steps.BoxEval

/-! Local divisibility up to a multiplier prime to p. This keeps arbitrary scalar denominators. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {p D c x y z : ℤ} {r n : ℕ}

def Local (p D x : ℤ) := ∃ u : ℤ, ¬ p ∣ u ∧ D ∣ u*x

lemma Local.of_dvd (hp : Prime p) (h : D ∣ x) : Local p D x :=
  ⟨1,hp.not_dvd_one,by simpa using h⟩

lemma Local.mul (h : Local p D x) (c : ℤ) : Local p D (c*x) := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,by rw [mul_left_comm]; exact dvd_mul_of_dvd_right h _⟩

lemma Local.add (hp : Prime p) (h : Local p D x) (k : Local p D y) :
    Local p D (x+y) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,k⟩ := k
  refine ⟨u*v,fun hd => (hp.dvd_or_dvd hd).elim hu hv,?_⟩
  rw [mul_add,mul_assoc u v y,mul_comm u v,mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right k _)

lemma Local.sub (hp : Prime p) (h : Local p D x) (k : Local p D y) :
    Local p D (x-y) := by
  simpa [sub_eq_add_neg] using h.add hp (k.mul (-1))

lemma Local.remove (hp : Prime p) (h : Local p D (c*x)) (hc : ¬p^(r+1) ∣ c) :
    Local p D (p^r*x) := by
  induction r generalizing c x with
  | zero =>
    rw [zero_add,pow_one] at hc
    obtain ⟨u,hu,h⟩ := h
    exact ⟨u*c,fun hd => (hp.dvd_or_dvd hd).elim hu hc,by simpa [mul_assoc] using h⟩
  | succ r ih =>
    by_cases hd : p ∣ c
    · obtain ⟨v,rfl⟩ := hd
      have hv : ¬p^(r+1) ∣ v := fun e => hc (by
        rw [pow_succ' p (r+1)]
        exact mul_dvd_mul_left _ e)
      rw [pow_succ,mul_assoc]
      exact ih (c:=v) (by rwa [mul_left_comm,← mul_assoc]) hv
    obtain ⟨u,hu,h⟩ := h
    exact Local.mul (x:=x) ⟨u*c,fun e => (hp.dvd_or_dvd e).elim hu hd,
      by rwa [mul_assoc]⟩ _


end

end Steps.Box
