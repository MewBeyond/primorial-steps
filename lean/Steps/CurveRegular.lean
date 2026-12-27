import Steps.CurveSmooth

/-! The list of primes covers all points at which both factors are nonzero. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S T : Finset ι} {u y : ι → ℤ} {a b X : ℤ} {g : ℕ → ℤ → ℤ}
  {M N Q p n j e k R : ℕ} {F : Frame}

set_option exponentiation.threshold 24000

lemma witness_price (hb : |b| ≤ (M:ℤ)) (hm : (F.size:ℤ) ≤ (M:ℤ)) (hn : n < F.s)
    (he : e+n+1 ≤ F.peak) (hs : Small S u M e (n+1) g) {i : ι} (hi : i ∈ S)
    (hy : |y i| ≤ (M:ℤ)) : |witness b n g (u i) (y i)| ≤ (M:ℤ)^F.price := by
  have hp := F.one M hm
  rw [witness,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul hb (hs _ le_rfl _ hi) (abs_nonneg _) (by positivity))
    (derivative_price hs hm hn he hy hi) (abs_nonneg _) (by positivity)).trans ?_
  rw [← pow_succ',← pow_add]
  exact pow_le_pow_right₀ hp (by unfold Frame.price;omega)

lemma regular (hb : Slice S u y b Q N) (hu : SupplyAt F.price Q N M)
    (hm : (F.size:ℤ) ≤ (M:ℤ)) (hb0 : b ≠ 0) (hb1 : |b| ≤ (M:ℤ)) (hy : ∀ i ∈ S, |y i| ≤ (M:ℤ))
    (hf : Family (n+1) g) (hs : Small S u M e (n+1) g) (hn : n < F.s)
    (he : e+n+1 ≤ F.peak) (h : ∀ i ∈ S, form (n+1) g (u i) (y i) = 0)
    (hc : ∀ i ∈ S, g (n+1) (u i) ≠ 0)
    (hd : ∀ i ∈ S, form n (diff g) (u i) (y i) ≠ 0) :
    S.card ≤ (21*F.s)*N^3*Q := by
  obtain ⟨A,hA,ha,hz⟩ := hu
  refine le_trans (by_cover (S:=S) (k:=(21*F.s)*N^2*Q) A
    (fun p i => ¬(p:ℤ) ∣ witness b n g (u i) (y i)) ?_ ?_) ?_
  · intro i hi
    exact hz _ (mul_ne_zero (mul_ne_zero hb0 (hc _ hi)) (hd _ hi))
      (witness_price hb1 hm hn he hs hi (hy _ hi))
  · intro T ht _ p hp hw
    obtain ⟨hp,hl,hu⟩ := ha p hp
    exact smooth (F:=F) (hb.down ht) hf hn hp hl.le hu (fun _ hi => h _ (ht hi)) hw
  exact (Nat.mul_le_mul_right _ hA).trans_eq (by ring)


end

end Steps.Curve
