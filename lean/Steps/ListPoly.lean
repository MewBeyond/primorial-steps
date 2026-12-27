import Steps.SavingsIndex

/-! A small coefficient verifier over the integers, interpreted in Q[X].
Entry zero is the constant term. No canonical normal form is required. -/

namespace Steps.Coeffs

open Nat Polynomial
open scoped Classical

noncomputable def poly : List ℤ → ℚ[X]
  | [] => 0
  | a::t => C (a:ℚ) + X*poly t

noncomputable def plus : List ℤ → List ℤ → List ℤ
  | [],v => v
  | u,[] => u
  | a::u,b::v => (a+b)::plus u v

noncomputable def times (u v : List ℤ) : List ℤ :=
  match u with
  | [] => []
  | a::t => plus (v.map (a*·)) (0::times t v)

noncomputable def power (u : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n+1 => times u (power u n)

noncomputable def grade : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, a::u => (i*a)::grade (i+1) u

noncomputable def diff (u : List ℤ) := grade 1 u.tail

noncomputable def lastOK : ℕ → List ℤ → Bool
  | 0, [a] => a != 0
  | i+1, _::t => lastOK i t
  | _, _ => false

lemma single (z : ℤ) : poly [z] = C (z:ℚ) := by simp [poly]

lemma sum (u v : List ℤ) : poly (plus u v) = poly u + poly v := by
  induction u generalizing v with
  | nil => simp [plus,poly]
  | cons a u ih =>
    cases v with
    | nil => simp [plus,poly]
    | cons b v =>
      rw [plus,poly,poly,poly,ih,Int.cast_add,map_add]
      ring

lemma scale (a : ℤ) (u : List ℤ) : poly (u.map (a*·)) = C (a:ℚ)*poly u := by
  induction u with
  | nil => simp [poly]
  | cons b u ih =>
    rw [List.map_cons,poly,ih,poly,Int.cast_mul,map_mul]
    ring

lemma product (u v : List ℤ) : poly (times u v) = poly u * poly v := by
  induction u with
  | nil => simp [times,poly]
  | cons a u ih =>
    rw [times,sum,scale,poly,ih,poly,Int.cast_zero,map_zero]
    ring

lemma powers (u : List ℤ) (n : ℕ) : poly (power u n) = poly u ^ n := by
  induction n with
  | zero => simp [power,single]
  | succ n ih => rw [power,product,ih,pow_succ,mul_comm]

lemma graded (i : ℕ) (u : List ℤ) :
    poly (grade i u) = C (i:ℚ)*poly u+X*derivative (poly u) := by
  induction u generalizing i with
  | nil => simp [grade,poly]
  | cons a u ih =>
    rw [grade,poly,ih,poly,derivative_add,derivative_mul,derivative_X,derivative_C,
      Int.cast_mul,Int.cast_natCast,map_mul,Nat.cast_succ,map_add,map_one]
    ring

lemma differentiated (u : List ℤ) : poly (diff u) = derivative (poly u) := by
  cases u with
  | nil => simp [poly,diff,grade]
  | cons a u =>
    rw [diff,List.tail_cons,graded,poly,derivative_add,derivative_mul,derivative_X,
      derivative_C,Nat.cast_one,map_one]
    ring

lemma degree {n : ℕ} {u : List ℤ} (h : lastOK n u = true) :
    poly u ≠ 0 ∧ (poly u).natDegree = n := by
  induction n generalizing u with
  | zero =>
    rcases u with _|⟨a,_|⟨b,u⟩⟩
    · simp [lastOK] at h
    · simp [lastOK] at h
      simp [single,h]
    simp [lastOK] at h
  | succ n ih =>
    rcases u with _|⟨a,u⟩
    · simp [lastOK] at h
    obtain ⟨hp,hg⟩ := ih (u := u) h
    have hd : (poly (a::u)).natDegree = n+1 := by
      rw [poly,natDegree_C_add,natDegree_X_mul hp,hg]
    exact ⟨fun h₀ => by simp [h₀] at hd,hd⟩

end Steps.Coeffs
