import Steps.SpacingLimit

/-! A certificate for arbitrarily small endpoint constants. It can be
    extended by one term without losing the endpoint saving. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def Build (m k b : ℕ) : Prop :=
  ∀ B : ℕ, 0 < B → ∃ x T : ℕ, B ≤ x ∧ 0 < T ∧
    (∀ i < m, Full k (T^k * (x+i*b))) ∧ B*T^(k-1) ≤ x^powerIndex m k

lemma full_mul {k x y : ℕ} (hx : Full k x) (hy : Full k y) : Full k (x*y) := by
  refine ⟨Nat.mul_pos hx.1 hy.1,?_⟩
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim
    (fun h => dvd_mul_of_dvd_left (hx.2 _ hp h) _)
    (fun h => dvd_mul_of_dvd_right (hy.2 _ hp h) _)

lemma full_pow_more {k r x : ℕ} (hx : 0 < x) (hr : k ≤ r) : Full k (x^r) :=
  ⟨Nat.pow_pos hx,fun _ hp h => dvd_trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) _)
    (pow_dvd_pow _ hr)⟩

lemma full_with {k T x : ℕ} (ht : 0 < T) (hx : 0 < x)
    (h : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ T ∨ p^k ∣ x) : Full k (T^k*x) := by
  refine ⟨by positivity,?_⟩
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h₁|h₁
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h₁) k) _
  exact (h _ hp h₁).elim (fun hu => dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hu _) _)
    (fun hu => dvd_mul_of_dvd_right hu _)

lemma Build.extend {m k b : ℕ} (h : Build m k b) (hm : 2 ≤ m) :
    Build (m+1) k b := by
  intro B hB
  let c := 1+m*b
  have hc : 0 < c := by unfold c;omega
  obtain ⟨x,T,hx,ht,hf,hu⟩ := h (B*c^(k-1)) (by positivity)
  have hx' : B ≤ x := (Nat.le_mul_of_pos_right B (by positivity)).trans hx
  let z := x+m*b
  have hz : 0 < z := by unfold z;omega
  have hl : z ≤ c*x := by
    unfold z c
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
  refine ⟨x,T*z,hx',by positivity,?_,?_⟩
  · intro i hi
    rw [mul_pow]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
    · subst i
      change Full k (T^k * z^k * z)
      rw [mul_assoc,← pow_succ]
      exact full_mul (full_power ht) (full_pow_more hz (by omega))
    rw [mul_right_comm]
    exact full_mul (hf i he) (full_power hz)
  have he : powerIndex (m+1) k = powerIndex m k + (k-1) := by
    unfold powerIndex
    rw [show m+1-2 = m-2+1 by omega,mul_add,mul_one]
    omega
  calc
    _ ≤ B * (T * (c*x))^(k-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ hl) _)
    _ = (B*c^(k-1)*T^(k-1))*x^(k-1) := by simp only [mul_pow];ring
    _ ≤ x^powerIndex m k*x^(k-1) := Nat.mul_le_mul_right _ hu
    _ = _ := by rw [← pow_add,he]

lemma Build.more {m r k b : ℕ} (h : Build r k b) (hr : 2 ≤ r) (hm : r ≤ m) :
    Build m k b := by
  induction m,hm using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.extend (by omega)

theorem Build.fast {m k b : ℕ} (h : Build m k b) (hk : 1 ≤ k) (hb : 0 < b) :
    Fast m k := by
  intro B hB
  let J := B * b^den m k
  have hj : 0 < J := by unfold J;positivity
  obtain ⟨x,T,hx,ht,hf,hu⟩ := h J hj
  have hg : 0 < T^k := by positivity
  have he : B ≤ T^k*x := ((Nat.le_mul_of_pos_right B (by positivity)).trans hx).trans
    (Nat.le_mul_of_pos_left _ hg)
  refine ⟨T^k*x,T^k*b,he,by positivity,?_,?_⟩
  · intro i hi
    rw [mul_left_comm i,← mul_add]
    exact hf i hi
  have hx' : J*(T^k)^(k-1) ≤ x^num m k := by
    have h₁ := Nat.pow_le_pow_left hu k
    rw [mul_pow,pow_right_comm T (k-1) k,← pow_mul x,mul_comm (powerIndex m k)] at h₁
    exact (Nat.mul_le_mul_right _ ((pow_one J).ge.trans
      (Nat.pow_le_pow_right hj hk))).trans h₁
  calc
    _ = (T^k)^num m k * (J*(T^k)^(k-1)) := by
      unfold J den
      rw [mul_pow,pow_add (T^k) (num m k)]
      ring
    _ ≤ (T^k)^num m k * x^num m k := Nat.mul_le_mul_left _ hx'
    _ = _ := (mul_pow _ _ _).symm

end Steps.Spacing
