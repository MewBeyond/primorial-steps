import Steps.GainSample

/-! An exact finite input for every order at least two. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial

lemma prod_lower {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    2^s.card ≤ ∏ p ∈ s,p := by
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hs p hp).two_le)

theorem finite_gain {s : Finset ℕ} {k e H q : ℕ} {f : ℤ[X]}
    (hk : 2 ≤ k) (hf : f.eval 0 = 1) (hs : ∀ p ∈ s, Split f p)
    (he : q = ∏ p ∈ s,p) (hc : IsCoprime (k*(derivative f).eval 0) (q:ℤ))
    (hh : 1 < H) (hq : H ≤ q) (hw : H^2*3^s.card < 4^s.card)
    (hr : ∀ b : ℕ, q^k ≤ b → b < 2*q^k → Regular f e b) :
    Sample f k (q^k) e H := by
  have hp : 0 < q := by omega
  letI : NeZero q := ⟨hp.ne'⟩
  obtain ⟨A,hA,ha⟩ := root_table he hs (by omega : 1 ≤ k)
  have hs' : ∀ p ∈ s, p.Prime ∧ p ∣ q :=
    fun p h => ⟨(hs p h).1,he.symm ▸ dvd_prod_of_mem (fun p => p) h⟩
  let L := q^(k-1)
  have hl : 0 < L := pow_pos hp _
  have hd : q ∣ L := dvd_pow_self _ (by omega)
  have hb : q^k = q*L := by
    unfold L
    rw [← pow_succ',show (k-1).succ = k by omega]
  obtain ⟨t,_,ht⟩ := grid_shift hl hh hq hw hs' ha
  refine gain_from_cover (t := t) hp hl rfl hb hd (by omega)
    (hq.trans (Nat.le_of_dvd (pow_pos hp _) (dvd_pow_self _ (by omega)))) hf hc hr ?_
  intro y
  obtain ⟨i,_,hj⟩ := ht y
  exact ⟨A i,hA i,by rwa [hb]⟩

end Steps.Grid
