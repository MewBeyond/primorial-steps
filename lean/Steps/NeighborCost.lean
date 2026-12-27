import Steps.HigherParts

/-! Two seed rows with controlled common factors. -/

namespace Steps.Tree

open Nat Finset Polynomial Filter
open scoped Classical
open Steps.Grid Steps.Factors Steps.Lifting
open Steps.Spacing

lemma full_factor {k a u v x : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hx : 0 < x) (h : x = a^k*u) : Full k ((u*v)^k*x) := by
  apply full_with (Nat.mul_pos hu hv) hx
  intro p hp hd
  rw [h] at hd ⊢
  rcases hp.dvd_mul.mp hd with h₁|h₁
  · exact Or.inr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h₁) _) _)
  exact Or.inl (dvd_mul_of_dvd_left h₁ _)

lemma paid_pair {k D x : ℕ} (hx : 2 ≤ x) (hk : 0 < k) (hd : D^k ∣ pair x) :
    ∃ T : ℕ, 0 < T ∧ Full k (T^k*x) ∧ Full k (T^k*(x+1)) ∧ T*D^k ≤ 2*x^2 := by
  obtain ⟨a,b,rfl,⟨u,hu⟩,⟨v,hv⟩⟩ := split_pair hk hd
  have hp := Nat.pos_of_mul_pos_left (by omega : 0 < a^k*u)
  have hq := Nat.pos_of_mul_pos_left (by omega : 0 < b^k*v)
  refine ⟨u*v,Nat.mul_pos hp hq,full_factor hp hq (by omega) hu,?_,?_⟩
  · rw [mul_comm u v];exact full_factor hq hp (by omega) hv
  rw [mul_pow,show u*v*(a^k*b^k) = a^k*u*(b^k*v) by ring,← hu,← hv]
  nlinarith

def Funded (m k x D a b L C : ℕ) : Prop :=
  ∃ T : ℕ, 0 < T ∧ (∀ i < m, Full k (T^k*(a+i*b))) ∧ T*D^k ≤ C*x^L

lemma normal_row {k D x : ℕ} (hx : 2 ≤ x) (hk : 0 < k) (hd : D^k ∣ pair x) :
    Funded 2 k x D x 1 2 2 := by
  obtain ⟨T,ht,hf,hg,hu⟩ := paid_pair hx hk hd
  refine ⟨T,ht,fun i hi => ?_,hu⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · simpa using hf
  simpa using hg

lemma reverse_row {k D x : ℕ} (hx : 2 ≤ x) (hk : 0 < k) (hd : D^k ∣ pair x) :
    Funded 3 k x D 2 (x-1) 2 4 := by
  obtain ⟨T,ht,hf,hg,hu⟩ := paid_pair hx hk hd
  refine ⟨2*T,by positivity,fun i hi => ?_,by nlinarith only [hu]⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [zero_mul,add_zero,mul_pow,mul_right_comm,← pow_succ]
    exact full_mul (full_pow_more (by decide) (by omega)) (full_power ht)
  · rw [show 2+1*(x-1)=x+1 by omega,mul_pow,mul_assoc]
    exact full_mul (full_power (by decide)) hg
  rw [show 2+2*(x-1)=2*x by omega,mul_pow,mul_mul_mul_comm,← pow_succ]
  exact full_mul (full_pow_more (by decide) (by omega)) hf

end Steps.Tree
