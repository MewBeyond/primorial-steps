import Steps.LargeSquares
import Steps.BoxNat
import Steps.BoxCharge

/-! Choose one large square per exceptional index and record injectivity of its root. -/

namespace Steps.Box

open Finset Matrix Filter
open scoped Classical BigOperators

noncomputable section

variable {m N a b : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

def Points (m N a b : ℕ) (S : Finset ℕ) (t x : ℕ → ℕ) :=
  ∀ i ∈ S, i < m ∧ 0 < t i ∧ m < x i*N ∧ a+i*b = t i*x i^2

theorem select (m a b : ℕ) (hn : 0 < N) :
    ∃ t x, Points m N a b (largeRoots m (m/N) a b) t x := by
  let E := largeRoots m (m/N) a b
  have aux (i : ℕ) : ∃ t x : ℕ, i ∈ E → 0 < t ∧ m/N < x ∧ a + i * b = t * x ^ 2 := by
    by_cases hi : i ∈ E
    · obtain ⟨t,x,h⟩ := (mem_filter.mp hi).2
      exact ⟨t,x,fun _ => h⟩
    exact ⟨0,0,fun h => (hi h).elim⟩
  choose t x hx using aux
  exact ⟨t,x,fun i hi => ⟨mem_range.mp (mem_filter.mp hi).1,(hx i hi).1,
    (Nat.div_lt_iff_lt_mul hn).mp (hx i hi).2.1,(hx i hi).2.2⟩⟩

lemma Points.sub (h : Points m N a b S t x) (hs : R ⊆ S) : Points m N a b R t x :=
  fun i hi => h i (hs hi)

lemma Points.size (h : Points m N a b S t x) {i : ℕ} (hi : i ∈ S) :
    t i*x i^2 ≤ top m a b ∧ x i ≤ top m a b ∧ t i ≤ top m a b := by
  obtain ⟨hil,ht,hx,he⟩ := h i hi
  have hx' := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hx)
  have hu := term_le (a:=a) (b:=b) hil
  rw [he] at hu
  exact ⟨hu,(Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ ht).trans hu),(Nat.le_mul_of_pos_right _ (by positivity)).trans hu⟩

lemma Points.injective (h : Points m N a b S t x) (hm : N^2 ≤ m)
    (hc : a.Coprime b) : Set.InjOn x (S : Set ℕ) := by
  intro i hi j hj he
  obtain ⟨hi',_,hx,hi''⟩ := h i hi
  obtain ⟨hj',_,_,hj''⟩ := h j hj
  have hv : m < x i^2 := by
    have hn : N < x i := Nat.lt_of_mul_lt_mul_right (by rw [← pow_two];exact hm.trans_lt hx)
    exact hx.trans_le (by rw [pow_two]; exact Nat.mul_le_mul_left _ hn.le)
  rw [← he] at hj''
  have hd : x i^2 ∣ a+i*b := ⟨t i,hi''.trans (mul_comm _ _)⟩
  have hd' : x i^2 ∣ a+j*b := ⟨t j,hj''.trans (mul_comm _ _)⟩
  have hu := Nat.Coprime.coprime_dvd_left hd ((Nat.coprime_add_mul_right_left a b i).mpr hc)
  have hg : a+i*b ≡ a+j*b [MOD x i^2] :=
    (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hd').symm
  exact (Nat.ModEq.cancel_right_of_coprime hu.gcd_eq_one
    (hg.add_left_cancel' a)).eq_of_lt_of_lt (hi'.trans hv) (hj'.trans hv)


end

end Steps.Box
