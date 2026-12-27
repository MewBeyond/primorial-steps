import Steps.BoxLocal

/-! Interpolation by successive differences. Each point removed costs at most r powers of p. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {p D c x y z : ℤ} {r n : ℕ}

variable {ι : Type} {S : Finset ι} {u : ι → ℤ} {f : ℕ → ℤ}

lemma interpolate (hp : Prime p) (hh : n < S.card)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬p^(r+1) ∣ u i-u j)
    (hv : ∀ i ∈ S, Local p D (c*valAt (n+1) f (u i))) (z : ℤ) :
    Local p D (p^(r*n)*(c*valAt (n+1) f z)) := by
  induction n generalizing S c f with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp hh
    simpa [val_one] using hv i hi
  | succ n ih =>
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_lt_of_lt hh)
    obtain ⟨g,_,hg⟩ := quotient_shift n f (u j)
    have hr (i) (hi : i ∈ S.erase j) : Local p D (p^r*c*valAt (n+1) g (u i)) := by
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      rw [mul_assoc]
      apply Local.remove hp (c:=u i-u j) _ (hs _ hi _ hj hne)
      rw [mul_left_comm,hg,mul_sub]
      exact (hv _ hi).sub hp (hv _ hj)
    have ht := ih (S:=S.erase j) (by rw [card_erase_of_mem hj]; omega)
      (fun _ hi _ hk => hs _ (mem_erase.mp hi).2 _ (mem_erase.mp hk).2) hr
    have ha := (ht.mul (z-u j)).add hp ((hv j hj).mul (p^(r*(n+1))))
    convert ha using 1
    rw [mul_add r n, mul_one,pow_add]
    linear_combination -(p^(r*n)*p^r*c) * hg z


end

end Steps.Box
