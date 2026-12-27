import Steps.LastTranslate

/-! Non-asymptotic gain in the divisor of a polynomial value. -/

namespace Steps.Grid

open Nat Finset
open scoped Classical
open Polynomial

def Regular (f : ℤ[X]) (e b : ℕ) : Prop :=
  ∃ w : ℕ, b ≤ w ∧ w ≤ b^e ∧ f.eval (b:ℤ) = w ∧
    IsCoprime ((derivative f).eval (b:ℤ)) (w:ℤ)

def Sample (f : ℤ[X]) (k P e H : ℕ) : Prop :=
  ∃ x D : ℕ, P^k ≤ x ∧ x < (2*P)^(e*k+1) ∧ Root f (D^k) x ∧ H*x < 8*D^k

lemma sample_size {P e k x w b q H : ℕ} {f : ℤ[X]} (hp : 0 < P)
    (he : q^k = P) (hl : P ≤ b) (hh : b < 2*P) (hw : b ≤ w) (hc : w ≤ b^e)
    (hx : Root f (w^k*P) x) (ht : w^k ≤ x) (hu : x < w^k*(P+1)) (hd : H*x < 8*(w^k*P)) :
    Sample f k P e H := by
  refine ⟨x,w*q,(Nat.pow_le_pow_left (hl.trans hw) _).trans ht,hu.trans_le ?_,?_,?_⟩
  · rw [pow_succ,pow_mul]
    exact Nat.mul_le_mul
      (Nat.pow_le_pow_left (hc.trans (Nat.pow_le_pow_left hh.le _)) _) (by omega)
  · rwa [mul_pow,he]
  rwa [mul_pow,he]

theorem gain_from_cover {P q L k H e t : ℕ} {f : ℤ[X]}
    (hq : 0 < q) (hl : 0 < L) (he : q^k = P) (hp : P = q*L) (hd : q ∣ L)
    (hk : 1 ≤ k) (hh : H ≤ P) (hf : f.eval 0 = 1)
    (hg : IsCoprime (k*(derivative f).eval 0) (q:ℤ))
    (hr : ∀ b : ℕ, P ≤ b → b < 2*P → Regular f e b)
    (ht : ∀ y : ℕ, ∃ a : ℕ, Root f P a ∧ H*((y+(1+t*L)*a)%P) < 6*P) :
    Sample f k P e H := by
  subst hp
  have hpos := Nat.mul_pos hq hl
  obtain ⟨b,hb,hb',hm⟩ := multiplier hq hl hd hf hg t
  obtain ⟨w,hw,hc,hv,hj⟩ := hr b hb hb'
  have hw' := (hpos.trans_le hb).trans_le hw
  have hm' : w^k*(1+t*L) ≡ 1 [MOD q*L] := by
    rw [← Int.natCast_modEq_iff]
    push_cast
    rwa [hv] at hm
  obtain ⟨r,h₁,_,h₂⟩ := lift_root hw' (show (w:ℤ) ∣ f.eval (b:ℤ) by rw [hv]) hj hk
  have h₃ : Root f (w^k) r := by rwa [root_iff,Nat.cast_pow]
  obtain ⟨x,hx,h₄,h₅,h₆⟩ := combine hpos (pow_pos hw' _) hm' h₁ h₃ hh ht
  exact sample_size hpos he hb hb' hw hc hx h₄ h₅ h₆

end Steps.Grid
