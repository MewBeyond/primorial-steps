import Steps.BoxShelves
import Steps.BoxSplit

/-! The large-square bound for complete initial segments of reduced classes. -/

namespace Steps.Box

open Finset Filter
open scoped Classical BigOperators

noncomputable section

variable {m N a b P V : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

def cost (L : ℕ) := 1+42*((L+1)*3+1)

lemma apply_sections {L : ℕ} (hn : 0 < N)
    (hm' : 2 ≤ m) (hu : m ≤ N^(L+1))
    (hb : 0 < b) (hc : a.Coprime b) (hd : top m a b ≤ m^4)
    (hr : Rate m N) (cover : Sections m N a b) :
    (largeRoots m (m/N) a b).card*N ≤ cost L*m := by
  refine split_roots (C:=42*((L+1)*3+1)) hm' hn hb hc hr hd ?_
  intro S t x h hg
  refine shelves hn cover h hg (fun i hi => ?_)
  refine ((h.size hi).2.1.trans hd).trans ?_
  rw [pow_succ' m 3,pow_mul]
  exact Nat.mul_le_mul_left m (Nat.pow_le_pow_left hu _)

theorem initial {L : ℕ} (hn : Nat.factorial 10 ≤ N)
    (hm : N^2 ≤ m) (hu : m ≤ N^(L+1))
    (hb : 0 < b) (hc : a.Coprime b) (ht : top m a b ≤ m*b)
    (hr : Rate m N) (hz : N^180*b^13 ≤ m^30) :
    (largeRoots m (m/N) a b).card*N ≤ cost L*m := by
  have hn' : 2 ≤ N := le_trans (by decide) hn
  have hm' : 2 ≤ m := hn'.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hm)
  have hd := z_height (by omega) (by omega) hz ht
  refine apply_sections (by omega) hm' hu hb hc hd hr ?_
  intro S t x P hp h hg hl hx
  exact count_shelf h hn hm hp hb hc ht hd hr hz hg hl hx

end

end Steps.Box
