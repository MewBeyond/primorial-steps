import Steps.BlockNonzero
import Steps.Classes
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! Separate the complete periods according to the common divisor of index and level. -/

namespace Steps.Inverse

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Steps.Slope

def truncation {q : ℕ} (χ : DirichletCharacter ℂ q) (b : ℕ) (s : ℂ) :=
  ∑ j ∈ units b, χ j * (j : ℂ)^(-s)

lemma level_fiber {d b : ℕ} (hd : 0 < d) (hdb : d ∣ b) :
    (Ico 1 (b+1)).filter (fun i => i.gcd b = d) =
      (units (b/d)).image (fun i => d*i) := by
  ext i
  simp only [mem_filter,mem_Ico,mem_image,mem_units]
  constructor
  · rintro ⟨⟨hi,hb⟩,he⟩
    have hdv : d ∣ i := he ▸ Nat.gcd_dvd_left i b
    have hc := Nat.coprime_div_gcd_div_gcd (show 0 < i.gcd b by omega)
    rw [he] at hc
    exact ⟨i/d,⟨Nat.div_pos (Nat.le_of_dvd hi hdv) hd,
      Nat.div_le_div_right (by omega),hc⟩, Nat.mul_div_cancel' hdv⟩
  · rintro ⟨j,⟨hj,hb,hc⟩,rfl⟩
    have hg := Nat.gcd_mul_left d j (b/d)
    rw [Nat.mul_div_cancel' hdb,hc.gcd_eq_one,mul_one] at hg
    have hu := (Nat.le_div_iff_mul_le hd).mp hb
    rw [mul_comm] at hu
    exact ⟨⟨by exact Nat.mul_pos hd hj,by omega⟩,hg⟩

lemma nat_mul_cpow (a b : ℕ) (s : ℂ) :
    (↑(a*b) : ℂ)^s = (a : ℂ)^s * (b : ℂ)^s := by
  simpa using Complex.mul_cpow_ofReal_nonneg (show 0 ≤ (a : ℝ) by positivity)
    (show 0 ≤ (b : ℝ) by positivity) s

theorem detects {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : ∃ b, 0 < b ∧ q ∣ b ∧ truncation χ b s ≠ 0 := by
  obtain ⟨b,hb,hqb,hn⟩ := complete_period hq (fun i => χ i) (by simp)
    (fun i n => by simp [Nat.cast_add,Nat.cast_mul]) hs
  by_contra! h
  apply hn
  have hm : ∀ i ∈ Ico 1 (b+1), i.gcd b ∈ b.divisors :=
    fun i _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hb.ne'⟩
  rw [total,← sum_fiberwise_of_maps_to hm]
  refine sum_eq_zero fun d hd => ?_
  have hdb := (Nat.mem_divisors.mp hd).1
  have hd' := Nat.pos_of_mem_divisors hd
  rw [level_fiber hd' hdb,sum_image (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_left hd' hij)]
  have hf : (∑ x ∈ units (b/d), χ (↑(d*x)) * (↑(d*x) : ℂ)^(-s)) =
      χ d * (d : ℂ)^(-s) * truncation χ (b/d) s := by
    rw [truncation,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [nat_mul_cpow,Nat.cast_mul,map_mul]
    ring
  rw [hf]
  by_cases hc : d.Coprime q
  · have hv : q ∣ b/d := hc.symm.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hdb])
    rw [h _ (Nat.div_pos (Nat.le_of_dvd hb hdb) hd') hv, mul_zero]
  · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime d q).mp hc),zero_mul,zero_mul]

end

end Steps.Inverse
