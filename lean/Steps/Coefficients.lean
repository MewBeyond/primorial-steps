import Steps.Shapes

/-! The coefficient split for the finite four-term problem. -/

namespace Steps.Quartet

open Nat

def Clean (g n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∣ g ∨ p ^ 2 ∣ n

def SF (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → ¬p ^ 2 ∣ n

theorem clean_iff {g n : ℕ} (hg : Full 2 g) : Clean g n ↔ Full 2 (g * n) := by
  refine ⟨fun h => ⟨Nat.mul_pos hg.1 h.1, ?_⟩, fun h => ⟨Nat.pos_of_mul_pos_left h.1, ?_⟩⟩
  · intro p hp hd
    rcases hp.dvd_mul.mp hd with ha | ha
    · exact dvd_mul_of_dvd_left (hg.2 _ hp ha) _
    rcases h.2 _ hp ha with hv | hv
    · exact dvd_mul_of_dvd_left (hg.2 _ hp hv) _
    exact dvd_mul_of_dvd_right hv _
  · intro p hp hd
    by_cases hh : p ∣ g
    · exact Or.inl hh
    exact Or.inr (((hp.coprime_iff_not_dvd.mpr hh).pow_left 2).dvd_of_dvd_mul_left
      (h.2 _ hp (dvd_mul_of_dvd_right hd _)))

theorem decompose {n : ℕ} (hn : 0 < n) :
    ∃ A t : ℕ, SF A ∧ 0 < t ∧ n = A * t ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : ∀ p : ℕ, p.Prime → ¬p ^ 2 ∣ n
    · exact ⟨n, 1, ⟨hn, h⟩, by decide, by simp⟩
    push_neg at h
    obtain ⟨p, hp, u, he⟩ := h
    have hu : 0 < u := Nat.pos_of_mul_pos_left (he ▸ hn : 0 < p ^ 2 * u)
    have hlt : u < n := by
      rw [he]
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p ^ 2 from
        one_lt_pow₀ hp.one_lt (by decide)) hu
    obtain ⟨A, t, hA, ht, he'⟩ := ih _ hlt hu
    exact ⟨A,p*t,hA,Nat.mul_pos hp.pos ht, by rw [he, he']; ring⟩

lemma SF.dvd_of_support {A n : ℕ} (h : SF A)
    (hh : ∀ p : ℕ, p.Prime → p ∣ A → p ∣ n) : A ∣ n := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  by_cases he : 2 ≤ k
  · exact (h.2 p hp (Nat.pow_dvd_of_le_of_pow_dvd he hd)).elim
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp
  · rw [pow_one] at hd ⊢
    exact hh p hp hd

lemma SF.of_dvd {A t : ℕ} (h : SF A) (ht : t ∣ A) : SF t :=
  ⟨Nat.pos_of_dvd_of_pos ht h.1, fun p hp hd => h.2 p hp (dvd_trans hd ht)⟩

theorem coefficient_test {A t g : ℕ} (hA : SF A) (ht : 0 < t) :
    Clean g (A*t^2) ↔ A / A.gcd g ∣ t := by
  have hg : 0 < A.gcd g := Nat.gcd_pos_of_pos_left _ hA.1
  have ha := Nat.mul_div_cancel' (Nat.gcd_dvd_left A g)
  have hb := Nat.mul_div_cancel' (Nat.gcd_dvd_right A g)
  constructor
  · intro h
    have hd : A ∣ g*t := by
      apply hA.dvd_of_support
      intro p hp hpA
      rcases h.2 p hp (dvd_mul_of_dvd_left hpA _) with hh | hh
      · exact dvd_mul_of_dvd_left hh _
      by_cases hpt : p ∣ t
      · exact dvd_mul_of_dvd_right hpt _
      exact (hA.2 _ hp (((hp.coprime_iff_not_dvd.mpr hpt).pow_left 2 |>.pow_right 2).dvd_of_dvd_mul_right hh)).elim
    have hd' : A.gcd g * (A / A.gcd g) ∣ A.gcd g * (g / A.gcd g * t) := by
      rw [← mul_assoc, ha, hb]
      exact hd
    exact (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left hg hd')
  · intro hd
    refine ⟨Nat.mul_pos hA.1 (Nat.pow_pos ht), ?_⟩
    intro p hp hp'
    rcases hp.dvd_mul.mp hp' with hpa | hpt
    · rw [← ha] at hpa
      rcases hp.dvd_mul.mp hpa with h | h
      · exact Or.inl (dvd_trans h (Nat.gcd_dvd_right A g))
      exact Or.inr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_trans h hd) 2) _)
    exact Or.inr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpt) 2) _)

/-- A coefficient above the chosen cutoff is entirely visible in the cube
    parameter and a divisor of the exceptional support. -/
theorem tail_decomposition {A t g v : ℕ} (hA : SF A) (ht : 0 < t)
    (hg : g ∣ 6 ^ 5) (hc : (A*t^2).Coprime v) (h : Clean g (A*t^2)) :
    ∃ f s r : ℕ, f ∣ 6 ∧ f ∣ g ∧ f.Coprime v ∧ SF s ∧ s.Coprime (g*v) ∧
      0 < r ∧ r.Coprime v ∧ A = f*s ∧ A*t^2 = f*s^3*r^2 := by
  let f := A.gcd g
  let s := A / f
  have hfA : f ∣ A := Nat.gcd_dvd_left A g
  have hfg : f ∣ g := Nat.gcd_dvd_right A g
  have hf : SF f := hA.of_dvd hfA
  have he : f*s = A := Nat.mul_div_cancel' hfA
  have hsA : s ∣ A := ⟨f, he.symm.trans (mul_comm f s)⟩
  have hs : SF s := hA.of_dvd hsA
  have hfv : A.Coprime v := Nat.Coprime.coprime_dvd_left (dvd_mul_right A (t^2)) hc
  have hf6 : f ∣ 6 := hf.dvd_of_support fun p hp hd =>
    hp.dvd_of_dvd_pow (dvd_trans hd (dvd_trans hfg hg))
  have hsg : s.Coprime g := by
    apply Nat.coprime_of_dvd
    intro p hp hps hpg
    have hpf : p ∣ f := Nat.dvd_gcd (dvd_trans hps hsA) hpg
    apply hA.2 p hp
    rw [← he, pow_two]
    exact mul_dvd_mul hpf hps
  obtain ⟨r, hr⟩ := (show s ∣ t from (coefficient_test hA ht).mp h)
  have hrp : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ ht : 0 < s * r)
  have hrt : r ∣ t := ⟨s, hr.trans (mul_comm _ _)⟩
  have hrv : r.Coprime v := Nat.Coprime.coprime_dvd_left
    (dvd_mul_of_dvd_right (dvd_trans hrt (dvd_pow_self _ (by decide : 2 ≠ 0))) _) hc
  refine ⟨f, s, r, hf6, hfg, Nat.Coprime.coprime_dvd_left hfA hfv, hs,
    hsg.mul_right (Nat.Coprime.coprime_dvd_left hsA hfv), hrp, hrv, he.symm, ?_⟩
  rw [hr, ← he]
  ring

lemma forced_nine {g x v : ℕ} (hv : v < x) (hg : ¬3 ∣ g) (hm : ¬3 ∣ v)
    (hp : Clean g (x-v)) (hx : Clean g x) (hy : Clean g (x+v)) (hz : Clean g (x+2*v)) :
    9 ∣ x ∨ 9 ∣ x+v := by
  have aux {n : ℕ} (h : Clean g n) : 3 ∣ n → 9 ∣ n :=
    fun hd => (h.2 3 Nat.prime_three hd).resolve_left hg
  have h₁ := aux hp
  have h₂ := aux hx
  have h₃ := aux hy
  have h₄ := aux hz
  rcases (show x = 3*(x/3) ∨ x = 3*(x/3)+1 ∨ x = 3*(x/3)+2 by omega)
      with he | he | he <;>
    rcases (show v = 3*(v/3)+1 ∨ v = 3*(v/3)+2 by omega) with he' | he' <;> omega

lemma even_step {N d : ℕ} (h : Progression 2 4 N d) : 2 ∣ d := by
  have aux (i : ℕ) (hi : i < 4) : 2 ∣ N+i*d → 4 ∣ N+i*d := (h i hi).2 2 Nat.prime_two
  have h₀ := aux 0 (by decide)
  have h₁ := aux 1 (by decide)
  have h₂ := aux 2 (by decide)
  have h₃ := aux 3 (by decide)
  omega

end Steps.Quartet
