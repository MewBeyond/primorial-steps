import Steps.BoxCluster
import Mathlib.Data.Fintype.BigOperators

/-! Residue tuples distinguish roots in any interval of diameter less than the nth root of the modulus. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S : Finset ι} {u : ι → ℤ} {f : ℕ → ℤ}
  {a D z : ℤ} {b p n : ℕ}

lemma power_gap {x y : ℤ} (hn : 0 < n) (hb : 0 < b)
    (h : ∀ p ∈ b.primeFactors, residue b n p x = residue b n p y) :
    b ∣ (x-y).natAbs^n := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr (fun p k hp hd => ?_)
  by_cases hk : k = 0
  · simp [hk]
  have hm := Nat.mem_primeFactors.mpr ⟨hp,
    (dvd_pow_self p hk).trans hd,hb.ne'⟩
  have hj : (p:ℤ)^(level b n p+1) ∣ x-y := Int.modEq_iff_dvd.mp (h _ hm).symm
  have hh := Int.natAbs_dvd_natAbs.mpr (pow_dvd_pow_of_dvd hj n)
  rw [Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_pow,← pow_mul] at hh
  exact (pow_dvd_pow p (((hp.pow_dvd_iff_le_factorization hb.ne').mp hd).trans
    (level_span hn hm).2)).trans hh

theorem separate_count (hn : 0 < n) (hb : 0 < b) (hc : IsCoprime (b:ℤ) a)
    (hd : D ≠ 0) (hz : valAt (n+1) f z = -D*a)
    (h : ∀ i ∈ S, D*(b:ℤ) ∣ valAt (n+1) f (u i))
    (hu : Set.InjOn u (S : Set ι))
    (hg : ∀ i ∈ S, ∀ j ∈ S, u i ≠ u j → ¬ b ∣ (u i-u j).natAbs^n) :
    S.card ≤ n^b.primeFactors.card := by
  let W := fun p => S.image (residue b n p ∘ u)
  let g (i : ι) : ∀ p ∈ b.primeFactors, ℤ := fun p _ => residue b n p (u i)
  have hm : Set.MapsTo g (↑S) (↑(b.primeFactors.pi W)) := by
    intro i hi
    exact mem_pi.mpr fun p _ => mem_image.mpr ⟨i,hi,rfl⟩
  have hi : Set.InjOn g (↑S) := by
    intro i hi j hj he
    refine hu hi hj ?_
    by_contra hne
    have hv := power_gap (x:=u i) (y:=u j) hn hb (fun p hp => congrFun (congrFun he p) hp)
    exact hg _ hi _ hj hne hv
  refine (card_le_card_of_injOn g hm hi).trans ?_
  rw [card_pi,← prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => residue_count hn hc hd hz h hp)

theorem local_count (hn : 0 < n) (hb : 0 < b) (hc : IsCoprime (b:ℤ) a)
    (hd : D ≠ 0) (hz : valAt (n+1) f z = -D*a)
    (h : ∀ i ∈ S, D*(b:ℤ) ∣ valAt (n+1) f (u i))
    (hu : Set.InjOn u (S : Set ι))
    (hg : ∀ i ∈ S, ∀ j ∈ S, (u i-u j).natAbs^n < b) :
    S.card ≤ n^b.primeFactors.card := by
  refine separate_count hn hb hc hd hz h hu ?_
  intro i hi j hj he hv
  exact (hg _ hi _ hj).not_ge (Nat.le_of_dvd (Nat.pow_pos (Int.natAbs_pos.mpr
    (sub_ne_zero.mpr he))) hv)

end

end Steps.Box
