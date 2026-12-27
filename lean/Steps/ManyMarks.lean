import Steps.Degrees
import Steps.SpacingBase

/-! A progression of any fixed length, including the additional mark at
    infinity, from one explicit slice of the integer inequality. -/

namespace Steps.Pack

open Nat Finset
open scoped Classical

def RadicalMarks (m t C : ℕ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    top m a b ^ ((m-1)*t) ≤ C * top m a b * (rad b * rad (Spacing.form m a b))^t

def allowance (n d t K : ℕ) :=
  (n^d * (K * (Nat.factorial n)^d) * ((n+1)^d+1))^t

lemma form_budget {p : List ℕ} {n : ℕ} (h : ∀ i ∈ p, i ≤ n) :
    form p 1 1 ≤ (n+1)^p.length := by
  induction p with
  | nil => simp [form]
  | cons j p ih =>
    have ht : 1+j*1 ≤ n+1 := by have := h j List.mem_cons_self;omega
    rw [List.length_cons,pow_succ']
    exact Nat.mul_le_mul ht (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem obtain_marks {n d t K : ℕ} (hn : 0 < n) (hd : d = 2^(n-1)) (ht : 0 < t)
    (hk : 0 < K) (h : Slice (d*t) K) : RadicalMarks (n+1) t (allowance n d t K) := by
  intro x y hx hy hc
  obtain ⟨p,q,hs⟩ := alternating hn
  rw [← hd] at hs
  obtain ⟨hg,hsu⟩ := hs.support hx hc
  obtain ⟨hp,hq,h0,h1,hj⟩ := hs
  let H := top (n+1) x y
  let B := (n+1)^d+1
  have hB : 0 < B := Nat.succ_pos _
  have hy' : y ≤ H := (Nat.le_mul_of_pos_left y hn).trans (Nat.le_add_left _ x)
  have hx' : x ≤ H := Nat.le_add_right _ _
  have hH := hx.trans_le hx'
  have hp' : form p 1 1 < B :=
    Nat.lt_succ_of_le ((form_budget (fun i hi => (h0 i hi).1)).trans_eq (by rw [hp]))
  have hq' : form q 1 1 < B :=
    Nat.lt_succ_of_le ((form_budget (fun i hi => (h1 i hi).1)).trans_eq (by rw [hq]))
  have nd : n ≤ d := by have := (Nat.lt_two_pow_self (n := n-1));omega
  have dp : 0 < d := hn.trans_le nd
  obtain ⟨U,V,hu,hv,he⟩ := split_tail hB hx' hy' hp hq hp' hq' nd (hj.test _ _)
  have hf : 0 < Spacing.form (n+1) x y := prod_pos fun _ _ => by omega
  have hp0 := (Nat.pow_pos hx).trans_le (Diff.form_ge p x y)
  have hq0 := (Nat.pow_pos hx).trans_le (Diff.form_ge q x y)
  have hL : 0 < B*H^(d-n) := by positivity
  have hb := bound_odd hk h (by positivity) hp0 hq0 hf hy hL hg hsu he hu hv
  have hQ : (x+y)^d ≤ form q x y := by
    rw [← hq]
    exact unit_lower (fun i hi => (h1 i hi).2) _ _
  have hh : H^d ≤ n^d*form q x y := by
    have hu' : H ≤ n*(x+y) := by
      rw [mul_add]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hn) _
    exact (Nat.pow_le_pow_left hu' _).trans (by rw [mul_pow];exact Nat.mul_le_mul_left _ hQ)
  let M := K * (Nat.factorial n)^d * (rad (Spacing.form (n+1) x y) * (rad y * B))
  have hw := normalized (M := M) hH dp ht nd hn hh (by
    unfold M;simp only [mul_assoc] at hb ⊢;exact hb)
  refine hw.trans_eq ?_
  rw [allowance]
  dsimp only [M,B,H]
  simp only [mul_pow]
  ring

end Steps.Pack
