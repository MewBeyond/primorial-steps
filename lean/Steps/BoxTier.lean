import Steps.BoxScale

/-! Normalized horizontal and vertical bounds on one multiplicative interval. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N B P a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

def Tier (m N P : ℕ) (S : Finset ℕ) (t x : ℕ → ℕ) :=
  ∀ i ∈ S, m < t i*N^3 ∧ m*P < x i*N ∧ x i ≤ m*P

lemma Tier.sub (h : Tier m N P S t x) (hs : R ⊆ S) : Tier m N P R t x :=
  fun i hi => h i (hs hi)

lemma Tier.core_bounds (h : Points m N a b S t x) (hn : 0 < N) (hm : 0 < m)
    (hh : Height m N B a b) (g : Tier m N P S t x)
    {i : ℕ} (hi : i ∈ S) : t i*P^2 ≤ m*B^2 ∧ P ≤ B := by
  obtain ⟨hg,hl,hu⟩ := g _ hi
  have hs : m^2*P^2 ≤ x i^2*N^2 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hl.le 2
  have he : N^3*(t i*P^2) ≤ m*B^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hm : 0 < m^2)
    calc
      _ = N^3*t i*(m^2*P^2) := by ring
      _ ≤ N^3*t i*(x i^2*N^2) := Nat.mul_le_mul_left _ hs
      _ = N^5*(t i*x i^2) := by ring
      _ ≤ N^5*top m a b := Nat.mul_le_mul_left _ (h.size hi).1
      _ ≤ m^3*B^2 := hh
      _ = _ := by ring
  refine ⟨(Nat.le_mul_of_pos_left _ (Nat.pow_pos hn)).trans he,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ hm
  exact (Nat.mul_le_mul_right _ hg.le).trans (by rwa [mul_comm (t i),mul_assoc])

lemma Tier.bounds (h : Points m N a b S t x) (s : Scale m N B)
    (hh : Height m N B a b) (g : Tier m N P S t x)
    {i : ℕ} (hi : i ∈ S) : t i*P^2 ≤ m*B^2 ∧ P ≤ B :=
  g.core_bounds h s.start (s.start.trans_le s.length) hh hi

def spread (m N B P b : ℕ) := (N^2*b+2*m*N^4*B^2)/(m*P^2)

def fluctuationWidth (m N B P b D : ℕ) :=
  (N^2*b+2*m*N^4*B^2*D)/(m*P^2)

lemma Tier.core_spread {D : ℕ} (h : Points m N a b S t x) (hn : 0 < N) (hm : 0 < m)
    (hh : Height m N B a b) (g : Tier m N P S t x)
    {X i j : ℕ} (hP : 0 < P) (hw : Inside S x X (P*N^2*D))
    (hi : i ∈ S) (hj : j ∈ S) : t i ≤ t j+fluctuationWidth m N B P b D := by
  have hi' := (g _ hi).2.1
  have hs : m^2*P^2 ≤ x i^2*N^2 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hi'.le 2
  have hgap : x j^2 ≤ x i^2+2*(m*P)*(P*N^2*D) := by
    have h₁ := (g _ hi).2.2
    have h₂ := (g _ hj).2.2
    have h₃ : x j-x i ≤ P*N^2*D := by have := (hw _ hi).1; have := (hw _ hj).2; omega
    have hv := Nat.mul_le_mul (show x j+x i ≤ 2*(m*P) by omega) h₃
    rw [← Nat.sq_sub_sq] at hv
    omega
  have hv : (t i-t j)*x i^2 ≤ m*b+2*m^2*N^2*B^2*D := by
    have he : t i*x i^2 ≤ m*b+t j*x j^2 := by
      rw [← (h _ hi).2.2.2,← (h _ hj).2.2.2]
      have := Nat.mul_le_mul_right b (h _ hi).1.le
      omega
    rw [Nat.sub_mul]
    have he' : t i*x i^2 ≤ m*b+t j*x i^2+2*m^2*N^2*B^2*D := by
      calc
        _ ≤ m*b+t j*(x i^2+2*(m*P)*(P*N^2*D)) :=
          he.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hgap) _)
        _ = m*b+t j*x i^2+2*m*N^2*D*(t j*P^2) := by ring
        _ ≤ m*b+t j*x i^2+2*m*N^2*D*(m*B^2) := Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (g.core_bounds h hn hm hh hj).1) _
        _ = _ := by ring
    omega
  suffices ht : t i-t j ≤ fluctuationWidth m N B P b D by omega
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < m*P^2)).mpr
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ = (t i-t j)*(m^2*P^2) := by ring
    _ ≤ (t i-t j)*(x i^2*N^2) := Nat.mul_le_mul_left _ hs
    _ = (t i-t j)*x i^2*N^2 := by ring
    _ ≤ (m*b+2*m^2*N^2*B^2*D)*N^2 := Nat.mul_le_mul_right _ hv
    _ = _ := by ring


lemma Tier.fluctuation {D : ℕ} (h : Points m N a b S t x) (s : Scale m N B)
    (hh : Height m N B a b) (g : Tier m N P S t x)
    {X i j : ℕ} (hP : 0 < P) (hw : Inside S x X (P*N^2*D))
    (hi : i ∈ S) (hj : j ∈ S) : t i ≤ t j+fluctuationWidth m N B P b D :=
  g.core_spread h s.start (s.start.trans_le s.length) hh hP hw hi hj

lemma Tier.change (h : Points m N a b S t x) (s : Scale m N B)
    (hh : Height m N B a b) (g : Tier m N P S t x)
    {X i j : ℕ} (hP : 0 < P) (hw : Inside S x X (P*N^2))
    (hi : i ∈ S) (hj : j ∈ S) : t i ≤ t j+spread m N B P b := by
  simpa only [fluctuationWidth,spread,mul_one] using
    (g.fluctuation (D:=1) (X:=X) h s hh hP (by simpa only [mul_one] using hw) hi hj)

end

end Steps.Box
