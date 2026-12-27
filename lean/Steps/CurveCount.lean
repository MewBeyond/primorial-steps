import Steps.CurveRepeated
import Steps.BoxRoots

/-! A count for every frame in terms of the cost of one smooth class. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section

variable {ι : Type} {S T : Finset ι} {u y : ι → ℤ} {a b X : ℤ} {g : ℕ → ℤ → ℤ}
  {M N Q p n j e k R : ℕ} {F : Frame}

lemma exceptional {c : ℕ → ℤ} (hk : k < F.size) (hc : c k ≠ 0) (ht : ∀ l > k, c l = 0)
    (hi : Set.InjOn u (S : Set ι)) (h : ∀ i ∈ S, block F.r c (vdeg F.r k) (u i) = 0) :
    S.card ≤ F.horizontal := by
  refine le_trans (level_card (n:=udeg F.r k) (c:=0)
    (q:=fun i => c (offset F.r (vdeg F.r k)+i)) hi ?_ (fun _ => rfl) ?_)
    (degrees (r:=F.r) (s:=F.s) (k:=k) hk).2
  · simpa only [decompose] using hc
  exact fun i hi => (leading_block (F:=F) ht (u i)).symm.trans (h _ hi)

theorem count_frame (hb : Slice S u y b Q N) (hu : SupplyAt F.price Q N M)
    (hm : (F.size:ℤ) ≤ (M:ℤ)) (hb0 : b ≠ 0) (hb1 : |b| ≤ (M:ℤ)) (hn : 1 ≤ N) (hc₀ : F.count ≤ 21*N) (hq : 1 ≤ Q)
    (hi : Set.InjOn u (S : Set ι)) (h : Fits S u y M) (hd : dependent F.r F.size S u y) :
    S.card ≤ 21*(N^4*Q) := by
  rcases S.eq_empty_or_nonempty with hemp|hs
  · simp [hemp]
  obtain ⟨c,hc⟩ := certify (F:=F) h hm hs hd
  obtain ⟨k,hk,hck,ht⟩ := hc.1
  have hv := (degrees (r:=F.r) (s:=F.s) (k:=k) hk).1
  let P (i : ι) := block F.r c (vdeg F.r k) (u i) = 0
  let R := S.filter P
  let T := S.filter fun i => ¬P i
  have hr : R ⊆ S := filter_subset _ _
  have hs' : T ⊆ S := filter_subset _ _
  have hR : R.card ≤ F.horizontal :=
    exceptional (F:=F) hk hck ht (hi.mono (show (R:Set ι) ⊆ S from hr)) (fun _ h => (mem_filter.mp h).2)
  have hT : T.card ≤ vdeg F.r k*((21*F.s)*N^3*Q) :=
    counted (hb.down hs') hu hm hb0 hb1 (fun _ hi => (h.2 _ (hs' hi)).2)
      (block_family _ _ c) ((block_small h hm hc hv).down hs') hv (by unfold Frame.peak;omega)
      (fun _ hi => from_blocks (F:=F) ht hk (hc.2.2 _ (hs' hi))) (fun _ hi => (mem_filter.mp hi).2)
  have hm' : 0 < N^3*Q := Nat.mul_pos (Nat.pow_pos (by omega)) hq
  rw [← filter_card_add_filter_neg_card_eq_card (s:=S) P]
  calc
    _ ≤ F.horizontal*(N^3*Q) + F.s*((21*F.s)*N^3*Q) :=
      Nat.add_le_add (hR.trans (Nat.le_mul_of_pos_right _ hm'))
        (hT.trans (Nat.mul_le_mul_right _ hv))
    _ = F.count*(N^3*Q) := by unfold Frame.count;ring
    _ ≤ (21*N)*(N^3*Q) := Nat.mul_le_mul_right _ hc₀
    _ = _ := by ring


def standard : Frame := ⟨12,10⟩

theorem count_window (hb : Budget S u y a b X Q N) (hu : Supply Q N M)
    (hm : 253 ≤ (M:ℤ)) (hb0 : b ≠ 0) (hb1 : |b| ≤ (M:ℤ)) (hn : 253 ≤ N) (hq : 1 ≤ Q)
    (hi : Set.InjOn u (S : Set ι)) (h : Fits S u y M) (hd : dependent 12 253 S u y) :
    S.card ≤ 21*(N^4*Q) := by
  have ht : standard.count ≤ 21*N :=
    le_trans (by decide : standard.count ≤ 21*253) (Nat.mul_le_mul_left _ hn)
  refine count_frame (F:=standard) hb.slice ?_ hm hb0 hb1 (by omega) ht hq hi h hd
  obtain ⟨A,hA,hp,he⟩ := hu
  refine ⟨A,hA,hp,fun z hz hs => he _ hz (hs.trans ?_)⟩
  exact pow_le_pow_right₀ (by omega) (by decide : standard.price ≤ 23000)

end

end Steps.Curve
