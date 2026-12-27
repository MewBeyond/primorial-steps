import Steps.Packing

/-! Tenth finite difference. A single base suffices for all coprime input pairs. -/

-- Only definitional reduction is needed, including for the finite tests.
noncomputable section

namespace Steps.Diff

open Nat Finset Pack

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

/-- The even and odd columns of row ten of Pascal's triangle, with multiplicity. -/
def left : List ℕ :=
  List.replicate 1 0 ++ List.replicate 45 2 ++ List.replicate 210 4 ++
    List.replicate 210 6 ++ List.replicate 45 8 ++ List.replicate 1 10

def right : List ℕ :=
  List.replicate 10 1 ++ List.replicate 120 3 ++ List.replicate 252 5 ++
    List.replicate 120 7 ++ List.replicate 10 9

def base : ℕ := 11 ^ 512 + 1

lemma left_length : left.length = 512 := by decide +kernel
lemma right_length : right.length = 512 := by decide +kernel

lemma left_eval (x y : ℕ) : form left x y =
    (x + 0 * y) ^ 1 * (x + 2 * y) ^ 45 * (x + 4 * y) ^ 210 *
      (x + 6 * y) ^ 210 * (x + 8 * y) ^ 45 * (x + 10 * y) ^ 1 := by
  simp only [left, form, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]

lemma right_eval (x y : ℕ) : form right x y =
    (x + 1 * y) ^ 10 * (x + 3 * y) ^ 120 * (x + 5 * y) ^ 252 *
      (x + 7 * y) ^ 120 * (x + 9 * y) ^ 10 := by
  simp only [right, form, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]

/-- The first ten coefficients agree, checked by exact natural-number arithmetic. -/
theorem packed : form left 1 base ≡ form right 1 base [MOD base ^ 10] := by
  rw [left_eval, right_eval]
  change _ % (base ^ 10) = _ % (base ^ 10)
  decide +kernel

theorem difference {x y z : ℕ} (hx : x ≤ z) (hy : y ≤ z) :
    ∃ U V : ℕ, U ≤ base * z ^ 502 ∧ V ≤ base * z ^ 502 ∧
      form left x y + y ^ 10 * V = form right x y + y ^ 10 * U :=
  split_tail (by decide : 0 < base) hx hy left_length right_length
    (by rw [left_eval]; decide +kernel) (by rw [right_eval]; decide +kernel) (by decide) packed

lemma form_ge (js : List ℕ) (x y : ℕ) : x ^ js.length ≤ form js x y := by
  induction js with
  | nil => simp [form]
  | cons j js ih =>
    rw [List.length_cons, pow_succ']
    exact Nat.mul_le_mul (Nat.le_add_right _ (j * y)) ih

private lemma form_divides {js : List ℕ} {J : Finset ℕ} (hj : ∀ j ∈ js, j ∈ J) (x y : ℕ) :
    form js x y ∣ (∏ i ∈ J, (x + i * y)) ^ js.length := by
  induction js with
  | nil => simp [form]
  | cons j js ih =>
    rw [List.length_cons, pow_succ']
    exact Nat.mul_dvd_mul (dvd_prod_of_mem _ (hj j (List.mem_cons_self)))
      (ih (fun i hi => hj i (List.mem_cons_of_mem j hi)))

/-- Split the eleven distinct marks before taking powers. -/
theorem support {x y : ℕ} (hx : 0 < x) (hxy : x.Coprime y) :
    (form left x y).gcd (form right x y) ≤ (Nat.factorial 10) ^ 512 ∧
    form left x y * form right x y ∣ (∏ i ∈ range 11, (x + i * y)) ^ 512 := by
  let E := (range 11).filter (fun i => i % 2 = 0)
  let O := (range 11).filter (fun i => ¬i % 2 = 0)
  let f := fun i => x + i * y
  let A := E.prod f
  let B := O.prod f
  have he : ∀ i ∈ left, i ∈ E := by decide +kernel
  have ho : ∀ i ∈ right, i ∈ O := by decide +kernel
  have ha : form left x y ∣ A ^ 512 := left_length ▸ form_divides he x y
  have hb : form right x y ∣ B ^ 512 := right_length ▸ form_divides ho x y
  have hp : A * B = ∏ i ∈ range 11, f i := Finset.prod_filter_mul_prod_filter_not _ _ _
  refine ⟨?_, by rw [← hp, mul_pow]; exact Nat.mul_dvd_mul ha hb⟩
  have he' : 0 < A := prod_pos (fun i _ => by change 0 < x + i * y; omega)
  have ho' : 0 < B := prod_pos (fun i _ => by change 0 < x + i * y; omega)
  have hdiv (i : ℕ) (hi : i ≤ 10) : f i ∣ A.lcm B := by
    have hmem : i ∈ range 11 := mem_range.mpr (by omega)
    by_cases h : i % 2 = 0
    · exact dvd_trans (dvd_prod_of_mem f (mem_filter.mpr ⟨hmem, h⟩)) (Nat.dvd_lcm_left A B)
    · exact dvd_trans (dvd_prod_of_mem f (mem_filter.mpr ⟨hmem, h⟩)) (Nat.dvd_lcm_right A B)
  have hl := Nat.lcm_pos he' ho'
  have h := product_budget hxy hx 10 f (fun _ _ => dvd_refl _) hdiv
  have hsmall : A.gcd B ≤ Nat.factorial 10 := by
    apply Nat.le_of_mul_le_mul_right _ hl
    rw [Nat.gcd_mul_lcm, hp]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) hl) h
  have hg := Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ (form right x y)) ha)
    (dvd_trans (Nat.gcd_dvd_right (form left x y) _) hb)
  rw [Nat.pow_gcd_pow] at hg
  exact (Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ he')) hg).trans
    (Nat.pow_le_pow_left hsmall _)

end Steps.Diff
