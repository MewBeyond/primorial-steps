import Steps.EndpointLog

/-! The filter of progressions of fixed length and order with last term tending to infinity. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical
open Filter

def heights (m k : ℕ) : Filter (ℕ × ℕ) :=
  comap (fun z => top m z.1 z.2) atTop ⊓
    principal {z | 0 < z.1 ∧ 0 < z.2 ∧ Progression k m z.1 z.2}

noncomputable def relative (m : ℕ) (f : ℕ → ℕ → ℕ) (z : ℕ × ℕ) : ℝ :=
  Real.log (f z.1 z.2)/Real.log (top m z.1 z.2)

noncomputable def index (m k : ℕ) (f : ℕ → ℕ → ℕ) : ℝ :=
  liminf (relative m f) (heights m k)

def Statistic (m : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, 0 < N → 0 < d → 0 < f N d ∧ f N d ≤ top m N d

lemma eventually_height {m k : ℕ} {P : ℕ × ℕ → Prop} :
    (∀ᶠ z in heights m k, P z) ↔
    ∃ T : ℕ, ∀ N d : ℕ, T ≤ top m N d → 0 < N → 0 < d → Progression k m N d → P (N,d) := by
  rw [heights,eventually_inf_principal,eventually_comap,eventually_atTop]
  constructor
  · rintro ⟨T,h⟩
    exact ⟨T,fun N d hx hn hd hr => h _ hx (N,d) rfl ⟨hn,hd,hr⟩⟩
  rintro ⟨T,h⟩
  refine ⟨T,fun x hx z he hr => ?_⟩
  exact h _ _ (hx.trans_eq he.symm) hr.1 hr.2.1 hr.2.2

lemma frequent_height {m k : ℕ} {P : ℕ × ℕ → Prop} :
    (∃ᶠ z in heights m k, P z) ↔
    ∀ T : ℕ, ∃ N d : ℕ, T ≤ top m N d ∧ 0 < N ∧ 0 < d ∧ Progression k m N d ∧ P (N,d) := by
  change (¬ ∀ᶠ z in heights m k, ¬P z) ↔ _
  rw [eventually_height]
  push Not
  rfl

lemma open_heights {m k : ℕ} (hm : 2 ≤ m) :
    ∃ᶠ _ in heights m k, True := by
  apply frequent_height.mpr
  intro T
  let g := weight k m (T+1) 1 ^ k
  have hg : 0 < g := pow_pos (weight_pos ..) _
  have hn := Nat.le_mul_of_pos_left (T+1) hg
  exact ⟨g*(T+1),g*1,(by omega : T ≤ g*(T+1)).trans (n_le ..),by omega,by omega,
    (shape_iff hm (Nat.succ_pos T) (Nat.coprime_one_right _) hg).mpr
      ⟨full_power (weight_pos ..),dvd_refl _⟩,trivial⟩

lemma lower_stat {m k : ℕ} {f : ℕ → ℕ → ℕ} :
    IsBoundedUnder (· ≥ ·) (heights m k) (relative m f) := by
  refine ⟨0,?_⟩
  change ∀ᶠ z in heights m k, 0 ≤ relative m f z
  exact Eventually.of_forall (fun _ => div_nonneg (Real.log_natCast_nonneg _)
    (Real.log_natCast_nonneg _))

lemma upper_stat {m k : ℕ} {f : ℕ → ℕ → ℕ} (hm : 2 ≤ m) (hf : Statistic m f) :
    IsCoboundedUnder (· ≥ ·) (heights m k) (relative m f) := by
  apply IsCoboundedUnder.of_frequently_le (a := (1:ℝ))
  have h : ∀ᶠ z in heights m k, relative m f z ≤ 1 := by
    apply eventually_height.mpr
    refine ⟨2,fun N d ht hn hd _ => ?_⟩
    have hx : (1:ℝ) < top m N d := by exact_mod_cast (show 1 < top m N d by omega)
    apply (div_le_one (Real.log_pos hx)).mpr
    obtain ⟨hp,hl⟩ := hf N d hn hd
    exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hl)
  exact ((open_heights hm).and_eventually h).mono (fun _ hx => hx.2)

end Steps.Spacing
