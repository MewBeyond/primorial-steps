import Steps.CurveCount
import Steps.BoxAltGrid

/-! A two-stage determinant bound in a single interval of abscissas. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {S : Finset ℕ} {x t : ℕ → ℕ} {a b X U V M Q N m P L : ℕ}

set_option exponentiation.threshold 4096

lemma budget_of {ι : Type} {S : Finset ι} {u y : ι → ℤ} {a b X U V : ℤ}
    (he : ∀ i ∈ S, equation a b X 0 (u i) (y i))
    (hx : ∀ i ∈ S, |u i| ≤ U) (hy : ∀ i ∈ S, |y i| ≤ V)
    (hv : volume 10 U V < b^4*(Q:ℤ)^45)
    (hh : ∀ T ⊆ S, Flat 10 T u y → T.card ≤ 21*N) : Budget S u y a b X Q N :=
  ⟨he,fun _ hw => (bound (n:=10) hx hy hw).trans_lt hv,fun T hT _ _ _ _ => hh T hT⟩

theorem grid_count (h : Grid S x t a b X 0 U V M) (hc : a.Coprime b)
    (hm : 253 ≤ M) (hn : 253 ≤ N) (hq : 1 ≤ Q) (ht : b ≤ M)
    (hd : Charges M N) (hk : 5^b.primeFactors.card ≤ N) (hs : Supply Q N M)
    (hb : U^5 < b) (h₁ : Nat.factorial 253*U^3003*V^1485 < b^1045)
    (h₂ : Nat.factorial 10*U^21*V^6 < b^4*Q^45) :
    S.card ≤ 21*(N^4*Q) := by
  obtain ⟨u,y,hf,hu,hx,hy,he,rfl,rfl⟩ := h.cast
  have hi : IsCoprime (b:ℤ) (a:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc.symm)
  simp only [Nat.cast_zero] at he hf hy
  refine count_window (u:=fun i => (x i:ℤ)-X) (y:=fun i => (t i:ℤ)-0) (a:=(a:ℤ)) (b:=(b:ℤ)) (X:=(X:ℤ)) (budget_of he hx hy ?_ ?_) hs (by omega)
    (by omega) (by simpa using ht) hn hq hu hf (rank_drop hx hy he (by exact_mod_cast h₁))
  · rw [volumeTen]
    exact_mod_cast h₂
  intro R hr ht'
  have hf' := show Fits R (fun i => (x i:ℤ)-X) (fun i => (t i:ℤ)-0) M from
    ⟨hf.1,fun _ h' => hf.2 _ (hr h')⟩
  have := wide (j:=5) (by omega) hi hd hk hf' (hu.mono (show (R:Set ℕ) ⊆ S from hr))
    (fun i h' l hl => h.diameter hb i (hr h') l (hr hl))
    (fun _ h' => he _ (hr h')) (by decide) ht'
  omega


end

end Steps.Curve
