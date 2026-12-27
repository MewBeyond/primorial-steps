import Steps.ManyTriples

/-! The quotient after removing a power from three coprime factors
    pays for all three simultaneously. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma clear_part {k T D x y : ℕ} (ht : 0 < T) (hx : 0 < x)
    (hc : x.Coprime y) (he : x*y=D^k*T) : Full k (T^k*x) := by
  apply full_with ht hx
  intro p hp hh
  have h₁ : p ∣ D^k*T := by rw [← he];exact dvd_mul_of_dvd_left hh _
  rcases hp.dvd_mul.mp h₁ with h|h
  · right
    have hg := (Nat.Coprime.of_dvd_left hh hc).pow_left k
    apply hg.dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) _) _
  exact Or.inl h

lemma mark_progression {u v T D k : ℕ} (hv : 0 < v) (hu : 3*v ≤ u)
    (hg : u.Coprime v) (he : u*v*(u-v)=D^k*T) :
    ∃ N d : ℕ, 0 < N ∧ 0 < d ∧ (2*T)^k*u ≤ top 3 N d ∧
      Progression k 3 N d ∧ N.gcd d ≤ 2*(2*T)^k := by
  have hx : 0 < u-v := by omega
  have hu' : 0 < u := by omega
  have ht : 0 < T := Nat.pos_of_mul_pos_left (by rw [← he];positivity : 0 < D^k*T)
  have h₁ : v.Coprime (u-v) := by
    have hh := hg.symm
    rw [show u=u-v+v by omega] at hh
    exact Nat.coprime_add_self_right.mp hh
  have h₂ : u.Coprime (u-v) := by simpa using gap_coprime (k := 1) (by omega) hg
  have h₃ := clear_part ht hv (Nat.coprime_mul_iff_right.mpr ⟨hg.symm,h₁⟩)
    (show v*(u*(u-v))=D^k*T by rw [← he];ring)
  have h₄ := clear_part ht hx (Nat.coprime_mul_iff_right.mpr ⟨h₂.symm,h₁.symm⟩)
    (show (u-v)*(u*v)=D^k*T by rw [← he];ring)
  have h₅ := clear_part ht (by omega) (Nat.coprime_mul_iff_right.mpr ⟨hg,h₂⟩)
    (show u*(v*(u-v))=D^k*T by rw [← mul_assoc];exact he)
  have hh := clear_three ht h₃ h₄ (by rwa [show v+(u-v)=u by omega]) h₁ (by omega)
  rwa [show v+(u-v)=u by omega] at hh

end Steps.Spacing
