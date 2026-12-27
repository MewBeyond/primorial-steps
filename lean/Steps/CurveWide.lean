import Steps.CurveEquipment
import Steps.BoxTier

/-! The height envelope dictated by balancing the two exact determinant estimates. -/

namespace Steps.Curve

open Finset Filter Steps.Box
open scoped Classical BigOperators

noncomputable section
variable {m N B P Q a b X T V W U J i j z L d e : ℕ} {S R : Finset ℕ} {t x : ℕ → ℕ}

set_option exponentiation.threshold 200000

structure Wide (m N B : ℕ) : Prop where
  big : Nat.factorial 10 ≤ N
  pos : 0 < B
  ample : N^50000 ≤ m
  space : N^10000*B^468 ≤ m^211

namespace Wide

lemma ten (s : Wide m N B) : 10 ≤ N := le_trans (by decide) s.big
lemma base (s : Wide m N B) : 1 < N := lt_of_lt_of_le (by decide) s.ten
lemma start (s : Wide m N B) : 0 < N := Nat.zero_lt_of_lt s.base

lemma unit (s : Wide m N B) : Scale m N 1 := by
  have ha : N^500 ≤ m := (Nat.pow_le_pow_right s.start (by decide : 500 ≤ 50000)).trans s.ample
  refine ⟨s.big,by decide,ha,?_⟩
  simpa only [one_pow,mul_one] using (Nat.pow_le_pow_right s.start (by decide : 50 ≤ 500)).trans ha

lemma length (s : Wide m N B) : N ≤ m := s.unit.length
lemma long (s : Wide m N B) : 10 ≤ m := s.ten.trans s.length
lemma positive (s : Wide m N B) : 0 < m := s.start.trans_le s.length

lemma limit (s : Wide m N B) (hd : d < 500) (he : e ≤ 2) : N^d*B^e < m := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 234 ≠ 0)).mp
  calc
    _ = N^(d*234)*B^(e*234) := by rw [mul_pow,← pow_mul,← pow_mul]
    _ ≤ N^117000*B^468 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right s.start (by omega)) (Nat.pow_le_pow_right s.pos (by omega))
    _ < m^23*(N^10000*B^468) := by
      have hx : N^117000 < m^23 := gain_power s.base s.ample (by decide)
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right
        (hx.trans_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos s.start))) (Nat.pow_pos s.pos)
    _ ≤ m^23*m^211 := Nat.mul_le_mul_left _ s.space
    _ = _ := by ring

lemma save (s : Wide m N B) (h : d < 50000*e) : N^d < m^e :=
  gain_power s.base s.ample h

lemma height (s : Wide m N B) (h : Height m N B a b) : top m a b ≤ m^4 := by
  have hv : B^2 ≤ m := by simpa using (s.limit (d:=0) (e:=2) (by decide) (by decide)).le
  refine ((Nat.le_mul_of_pos_left _ (Nat.pow_pos s.start)).trans h).trans ?_
  exact (Nat.mul_le_mul_left _ hv).trans_eq (by ring)

lemma step (s : Wide m N B) (h : Height m N B a b) : b ≤ m^4 := by
  have := s.long
  exact ((Nat.le_mul_of_pos_left b (by omega : 0 < m-1)).trans
    (Nat.le_add_left _ _)).trans (s.height h)

lemma bounds (s : Wide m N B) (h : Points m N a b S t x)
    (hh : Height m N B a b) (g : Tier m N P S t x) (hi : i ∈ S) :
    t i*P^2 ≤ m*B^2 ∧ P ≤ B :=
  g.core_bounds h s.start s.positive hh hi

end Wide

variable {H : ℕ}

lemma wide_envelope_budget (hn : 0 < N) (hm' : 0 < m)
    (hh : N^12000*H^234 ≤ m^913) (hb : B^2*m^3 ≤ N^6*H) : N^10000*B^468 ≤ m^211 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hm' : 0 < m^702)
  calc
    _ = N^10000*(B^2*m^3)^234 := by ring
    _ ≤ N^10000*(N^6*H)^234 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = N^11404*H^234 := by ring
    _ ≤ N^12000*H^234 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn (by decide))
    _ ≤ m^913 := hh
    _ = _ := by ring

lemma wide_envelope (hn : Nat.factorial 10 ≤ N) (hm : N^50000 ≤ m)
    (hh : N^12000*H^234 ≤ m^913) :
    ∃ B : ℕ, Wide m N B ∧ N^5*H ≤ m^3*B^2 := by
  let d := N^5*H/m^3
  let B := d.sqrt+1
  have hn' : 4 ≤ N := le_trans (by decide) hn
  have hm' := (Nat.pow_pos (by omega : 0 < N)).trans_le hm
  have he : N^5*H ≤ m^3*B^2 := by
    rw [mul_comm (m^3)]
    refine ((Nat.div_lt_iff_lt_mul (Nat.pow_pos hm' : 0 < m^3)).mp ?_).le
    rw [pow_two]
    exact Nat.lt_succ_sqrt d
  refine ⟨B,⟨hn,Nat.succ_pos _,hm,?_⟩,he⟩
  by_cases hz : d = 0
  · have hB : B = 1 := by simp [B,hz]
    rw [hB,one_pow,mul_one]
    exact (Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 10000 ≤ 50000)).trans
      (hm.trans (Nat.le_self_pow (by decide : 211 ≠ 0) _))
  have hd : 1 ≤ d.sqrt := Nat.le_sqrt.mpr (by simpa using (Nat.pos_of_ne_zero hz : 1 ≤ d))
  have hb : B^2*m^3 ≤ N^6*H := by
    calc
      _ ≤ (2*d.sqrt)^2*m^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by unfold B;omega) _)
      _ = 4*((d.sqrt*d.sqrt)*m^3) := by ring
      _ ≤ N*(N^5*H) := Nat.mul_le_mul hn' ((Nat.mul_le_mul_right _ (Nat.sqrt_le d)).trans
        (Nat.div_mul_le_self _ _))
      _ = _ := by ring
  exact wide_envelope_budget (by omega) hm' hh hb

end

end Steps.Curve
