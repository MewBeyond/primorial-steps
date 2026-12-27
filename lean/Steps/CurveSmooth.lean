import Steps.CurveCover
import Steps.CurveHeight

/-! A smooth slice has bounded size for each allowed prime. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S T : Finset ι} {u y : ι → ℤ} {a b X : ℤ} {g : ℕ → ℤ → ℤ}
  {M N Q p n j e k R : ℕ} {F : Frame}

def witness (b : ℤ) (n : ℕ) (g : ℕ → ℤ → ℤ) (x t : ℤ) :=
  b * g (n+1) x * form n (diff g) x t

lemma smooth (hb : Slice S u y b Q N) (hf : Family (n+1) g)
    (hn : n < F.s) (hp : p.Prime) (hl : Q ≤ p) (hu : p ≤ N*Q)
    (he : ∀ i ∈ S, form (n+1) g (u i) (y i) = 0)
    (hw : ∀ i ∈ S, ¬ (p:ℤ) ∣ witness b n g (u i) (y i)) :
    S.card ≤ (21*F.s)*N^2*Q := by
  have hx : S.card ≤ p*((n+1)*(21*N)) := by
    apply by_residue u hp.pos
    intro R hr j hj hv
    have h0 : ¬ (p:ℤ) ∣ g (n+1) (u j) :=
      fun hd => hw _ (hr hj) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    have hd := ordinate_count hf (Nat.prime_iff_prime_int.mp hp) h0
      (fun _ hi => he _ (hr hi)) hv
    apply by_degree y (p:ℤ) hd
    intro T ht i hi hy
    have hs := ht.trans hr
    have hh := hw _ (hs hi)
    have hc := invertible hp (z:=form n (diff g) (u i) (y i))
      (fun h => hh (dvd_mul_of_dvd_right h _))
    have ha := invertible hp (z:=b)
      (fun h => hh (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _))
    exact hb T hs p hl ha (fun l hl k hk => (hv l (ht hl)).trans (hv k (ht hk)).symm)
      _ _ hf (fun _ h => he _ (hs h)) (u i) (y i)
      (fun _ h => (hv _ (ht h)).trans (hv i (ht hi)).symm) hy hc
  exact (hx.trans (Nat.mul_le_mul hu (Nat.mul_le_mul_right _ (show n+1 ≤ F.s by omega)))).trans_eq
    (by ring)


end

end Steps.Curve
