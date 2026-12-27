import Steps.Ranges

/-! A reduction to two explicit finite tests. The tests are separate inputs.
    The unbounded theorem uses the prime-support estimate only in one direction. -/

namespace Steps.Quartet

open Nat Finset

def Domain (g v x : ℕ) : Prop :=
  (g*v, g) ∈ cases ∧ 0 < v ∧ v < x ∧ x < 2 ^ bits (g*v) ∧ x.Coprime v ∧
    (¬3 ∣ g → ¬3 ∣ v → 9 ∣ x ∨ 9 ∣ x+v)

def Hit (g v x : ℕ) : Prop := g*v = 36 ∧ g*(x-v) = 36

/-- Two bounded squarefree coefficients and the corresponding quadratic equation. -/
def PairChecks : Prop :=
  ∀ g v A B t s : ℕ, SF A → SF B → A.Coprime B → t.Coprime s → 0 < t → 0 < s →
    A ≤ cutoff (g*v) → B ≤ cutoff (g*v) → A / A.gcd g ∣ t → B / B.gcd g ∣ s →
    A*t^2 + v = B*s^2 → Domain g v (A*t^2) →
    Clean g (A*t^2-v) → Clean g (A*t^2+2*v) → Hit g v (A*t^2)

/-- At least one large coefficient, with both possible middle positions. -/
def TailChecks : Prop :=
  ∀ g v x f s r : ℕ, f ∣ 6 → f ∣ g → f.Coprime v → SF s → s.Coprime (g*v) →
    0 < r → r.Coprime v → cutoff (g*v) < f*s → Domain g v x →
    Clean g (x-v) → Clean g (x+2*v) →
    ((x = f*s^3*r^2 ∧ Clean g (x+v)) ∨ (x+v = f*s^3*r^2 ∧ Clean g x)) → Hit g v x

def Scanned : Prop :=
  ∀ g v x : ℕ, Domain g v x → Clean g (x-v) → Clean g x → Clean g (x+v) →
    Clean g (x+2*v) → Hit g v x

lemma tail_clean {g f s r : ℕ} (hf : f ∣ g) (hf' : f ∣ 6) (hs : SF s) (hr : 0 < r) :
    Clean g (f*s^3*r^2) := by
  have hp := Nat.pos_of_dvd_of_pos hf' (by decide : 0 < 6)
  refine ⟨Nat.mul_pos (Nat.mul_pos hp (Nat.pow_pos hs.1)) (Nat.pow_pos hr), ?_⟩
  intro p hpd hd
  rcases hpd.dvd_mul.mp hd with he | he
  · rcases hpd.dvd_mul.mp he with hh | hh
    · exact Or.inl (dvd_trans hh hf)
    exact Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans
      (pow_dvd_pow_of_dvd (hpd.dvd_of_dvd_pow hh) 2) (pow_dvd_pow s (by decide : 2 ≤ 3))) _) _)
  exact Or.inr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hpd.dvd_of_dvd_pow he) 2) _)

theorem finite_split : Scanned ↔ PairChecks ∧ TailChecks := by
  constructor
  · intro scan
    constructor
    · intro g v A B t s hA hB _ _ ht hs _ _ ha hb he hd hl hr
      exact scan g v _ hd hl ((coefficient_test hA ht).mpr ha)
        (he.symm ▸ (coefficient_test hB hs).mpr hb) hr
    · intro g v x f s r hf hg _ hs _ hr _ _ hd hl hu he
      have hh := tail_clean hg hf hs hr
      rcases he with ⟨he, hy⟩ | ⟨he, hx⟩
      · exact scan g v _ hd hl (he.symm ▸ hh) hy hu
      · exact scan g v _ hd hl hx (he.symm ▸ hh) hu
  rintro ⟨pairTest, tailTest⟩ g v x hd hl hx hy hr
  have hg := gcd_supported (in_cases.mp hd.1).2.2.2.1
  have hc := hd.2.2.2.2.1
  have hc' : (x+v).Coprime v := Nat.coprime_add_self_left.mpr hc
  obtain ⟨A,t,hA,ht,hx'⟩ := decompose hx.1
  obtain ⟨B,s,hB,hs,hy'⟩ := decompose hy.1
  have h₁ : Clean g (A*t^2) := hx' ▸ hx
  have h₂ : Clean g (B*s^2) := hy' ▸ hy
  rcases lt_or_ge (cutoff (g*v)) A with h | ha
  · obtain ⟨f,b,r,hf,hfg,hfv,hb,hbg,hr',hrv,he,ht'⟩ :=
      tail_decomposition hA ht hg (hx' ▸ hc) h₁
    exact tailTest g v x f b r hf hfg hfv hb hbg hr' hrv (he ▸ h) hd hl hr
      (.inl ⟨hx'.trans ht',hy⟩)
  rcases lt_or_ge (cutoff (g*v)) B with h | hb
  · obtain ⟨f,b,r,hf,hfg,hfv,hb',hbg,hr',hrv,he,ht'⟩ :=
      tail_decomposition hB hs hg (hy' ▸ hc') h₂
    exact tailTest g v x f b r hf hfg hfv hb' hbg hr' hrv (he ▸ h) hd hl hr
      (.inr ⟨hy'.trans ht',hx⟩)
  have hxy : (A*t^2).Coprime (B*s^2) := by
    rw [← hx', ← hy']
    exact Nat.coprime_self_add_right.mpr hc
  have hab := Nat.Coprime.coprime_dvd_left (dvd_mul_right A (t^2)) hxy
  have hAB := Nat.Coprime.coprime_dvd_right (dvd_mul_right B (s^2)) hab
  have hts := Nat.Coprime.coprime_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self t (by decide : 2 ≠ 0)) A) hxy
  have hTS := Nat.Coprime.coprime_dvd_right
    (dvd_mul_of_dvd_right (dvd_pow_self s (by decide : 2 ≠ 0)) B) hts
  subst x
  exact pairTest g v A B t s hA hB hAB hTS ht hs ha hb
    ((coefficient_test hA ht).mp h₁) ((coefficient_test hB hs).mp h₂) hy' hd hl hr

lemma explicit_progression : Progression 2 4 36 36 := by
  have check : ∀ i ∈ range 4, ∀ p ∈ range 145, p.Prime →
      p ∣ 36+i*36 → p^2 ∣ 36+i*36 := by decide +kernel
  intro i hi
  refine ⟨by omega, fun p hp ht => ?_⟩
  have hh := Nat.le_of_dvd (show 0 < 36+i*36 by omega) ht
  exact check i (mem_range.mpr hi) p (mem_range.mpr (by omega)) hp ht

lemma factor_full {g : ℕ} (hg : g ∈ factors) : Full 2 g := by
  have check : ∀ a ∈ factors, 0 < a ∧ a ≤ 36 ∧ ∀ p ∈ range 37, p.Prime →
      p ∣ a → p^2 ∣ a := by decide +kernel
  obtain ⟨ha,hu,hh⟩ := check g hg
  exact ⟨ha,fun p hp hd => hh p (mem_range.mpr ((Nat.le_of_dvd ha hd).trans_lt
    (by omega))) hp hd⟩

def Exact : Prop :=
  ∀ N d : ℕ, 0 < N → 0 < d → d ≤ 36 → (Progression 2 4 N d ↔ d = 36 ∧ N = 36)

lemma progression_of_row {g v x : ℕ} (hg : Full 2 g) (hx : v < x)
    (hl : Clean g (x-v)) (h₁ : Clean g x) (h₂ : Clean g (x+v)) (hr : Clean g (x+2*v)) :
    Progression 2 4 (g*(x-v)) (g*v) := by
  intro i hi
  rw [mul_left_comm i g, ← mul_add, ← clean_iff hg]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · simpa using hl
  · rwa [show x-v+1*v = x by omega]
  · rwa [show x-v+2*v = x+v by omega]
  · rwa [show x-v+3*v = x+2*v by omega]

theorem necessary (h : Exact) : Scanned := by
  intro g v x hd hl h₁ h₂ hr
  obtain ⟨_, hu, _, hfg, _⟩ := in_cases.mp hd.1
  have hg := factor_full hfg
  have hv := hd.2.1
  have hx := hd.2.2.1
  exact (h _ _ (Nat.mul_pos hg.1 (by omega : 0 < x-v)) (Nat.mul_pos hg.1 hv) hu).mp
    (progression_of_row hg hx hl h₁ h₂ hr)

theorem exact_of_scan (h : SupportGap) (scan : Scanned) : Exact := by
  intro N d hn hd hu
  constructor
  · intro hf
    let g := N.gcd d
    let a := N/g
    let v := d/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
    have hn' : g*a = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
    have hd' : g*v = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
    have ha := Nat.pos_of_mul_pos_left (hn'.symm ▸ hn : 0 < g*a)
    have hv := Nat.pos_of_mul_pos_left (hd'.symm ▸ hd : 0 < g*v)
    have hac : a.Coprime v := Nat.coprime_div_gcd_div_gcd hg
    have hc := Nat.coprime_add_self_left.mpr hac
    have ht : 2 ∣ g*v := hd'.symm ▸ even_step hf
    have hu' : g*v ≤ 36 := hd'.symm ▸ hu
    have hfg := ((shape_iff (k := 2) (by decide : 2 ≤ 4) ha hac hg).mp
      (by rwa [hn',hd'])).1
    have he := allowed (Nat.mul_pos hg hv) hu' ht hfg (dvd_mul_right g v)
    have hh (i : ℕ) (hi : i < 4) : Full 2 (g*(a+i*v)) := by
      rw [mul_add, mul_left_comm g i, hn', hd']
      exact hf i hi
    have hl : Full 2 (g*(a+v-v)) := by simpa using hh 0 (by decide)
    have h₁ : Full 2 (g*(a+v)) := by simpa using hh 1 (by decide)
    have h₂ : Full 2 (g*(a+v+v)) := by
      rw [show a+v+v = a+2*v by omega]
      exact hh _ (by decide)
    have hr : Clean g (a+v+2*v) := by
      rw [show a+v+2*v = a+3*v by omega, clean_iff hfg]
      exact hh _ (by decide)
    have lim := center_limit h hg hv (by omega) hc hu' ht hl h₁ h₂
    rw [← clean_iff hfg] at hl h₁ h₂
    have dom : Domain g v (a+v) := ⟨he, hv, by omega, lim, hc,
      fun h3 hv' => forced_nine (by omega) h3 hv' hl h₁ h₂ hr⟩
    have res := scan _ _ _ dom hl h₁ h₂ hr
    simpa [Hit,hn',hd'] using res
  · rintro ⟨rfl,rfl⟩
    exact explicit_progression

theorem exact_iff (h : SupportGap) : Exact ↔ PairChecks ∧ TailChecks :=
  (Iff.intro necessary (exact_of_scan h)).trans finite_split

theorem four_terms (h : SupportReal) (pairTest : PairChecks) (tailTest : TailChecks) :
    Exact := (exact_iff (support_of_real h)).mpr ⟨pairTest,tailTest⟩

theorem least (h : Exact) : IsLeast {d : ℕ | Fits 2 4 d} 36 := by
  refine ⟨⟨by decide,36,by decide,explicit_progression⟩, ?_⟩
  rintro d ⟨hd,N,hn,hf⟩
  by_contra! hu
  exact hu.ne ((h _ _ hn hd hu.le).mp hf).1

end Steps.Quartet
