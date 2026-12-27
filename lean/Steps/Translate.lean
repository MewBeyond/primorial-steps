import Steps.Prefix

/-! The alternating products on n+1 marks are compared with their translate. -/

namespace Steps.Pack

open Nat Finset
open scoped Classical

lemma lift_difference {A B X Y U V J K n y : ℕ}
    (h : A+y^n*V=B+y^n*U) (h' : X+y^n*K=Y+y^n*J)
    (hB : B ≡ Y [MOD y]) (hU : U ≡ J [MOD y]) (hV : V ≡ K [MOD y]) :
    A*Y ≡ B*X [MOD y^(n+1)] := by
  have hi : V*Y+J*B ≡ U*Y+K*B [MOD y] := by
    rw [add_comm (U*Y)]
    exact (hV.mul hB.symm).add (hU.symm.mul hB)
  have he : A*Y+y^n*(V*Y+J*B) = B*X+y^n*(U*Y+K*B) := by
    calc
      _ = (A+y^n*V)*Y+y^n*J*B := by ring
      _ = (Y+y^n*J)*B+y^n*U*Y := by rw [h];ring
      _ = _ := by rw [← h'];ring
  rw [pow_succ]
  exact (hi.mul_left' _).add_right_cancel (by rw [he])

def translate (q : List ℕ) : List ℕ := q.map Nat.succ

lemma translated (p q : List ℕ) (x y : ℕ) :
    form (p++translate q) x y = form p x y*form q (x+y) y := by
  simp only [translate,form,List.map_append,List.prod_append,List.map_map]
  congr 3
  funext i
  simp [Nat.succ_mul,add_comm,add_assoc]

lemma Joint.next {p q : List ℕ} {n : ℕ} (h : Joint n p q)
    (hp : p.length = q.length) (hn : n+1 ≤ p.length+q.length) :
    Joint (n+1) (p++translate q) (q++translate p) := by
  let T := form (p++translate q) 1 1 + form (q++translate p) 1 1 + 1
  refine joint_of_test (B := T) (by unfold T;omega) (by simp [translate,hp])
    (by unfold T;omega) (by unfold T;omega) (by simpa [translate] using hn) ?_
  obtain ⟨cs,ds,h⟩ := h
  rw [translated,translated]
  exact lift_difference (h 1 T) (h (1+T) T) (form_step _ _ _) (value_step _ _ _) (value_step _ _ _)

lemma Joint.test {p q : List ℕ} {n : ℕ} (h : Joint n p q) (x y : ℕ) :
    form p x y ≡ form q x y [MOD y^n] := by
  obtain ⟨cs,ds,h⟩ := h
  have he := congrArg (fun z : ℕ => z % (y^n)) (h x y)
  simpa only [Nat.add_mul_mod_self_left] using he

end Steps.Pack
