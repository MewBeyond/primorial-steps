import Steps.UnitPowers

/-! Odd powers amplify a freely chosen odd coordinate to a cube. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

lemma odd_expansion (D u v j : ℕ) :
    ∃ c d : ℕ, (unitPower D u v (2*j+1)).1 = (2*j+1)*u*(D*v^2)^j+u^3*c ∧
      (unitPower D u v (2*j+1)).2 = v*(D*v^2)^j+u^2*d := by
  induction j with
  | zero => exact ⟨0,0,by simp [unitPower],by simp [unitPower]⟩
  | succ j ih =>
    obtain ⟨c,d,hx,hy⟩ := ih
    refine ⟨(2*j+1)*(D*v^2)^j+(u^2+D*v^2)*c+2*D*v*d,
      v*(D*v^2)^j+(u^2+D*v^2)*d+2*v*((2*j+1)*(D*v^2)^j+u^2*c),?_,?_⟩
    all_goals
      rw [show 2*(j+1)+1 = 2*j+1+1+1 by omega,unitPower,unitPower]
      dsimp only
      rw [hx,hy,pow_succ (D*v^2)]
      ring

lemma odd_gain {D u v : ℕ} (hu : Odd u) : u^3 ∣ (unitPower D u v (u^2)).1 := by
  obtain ⟨j,hj⟩ := hu.pow (n := 2)
  obtain ⟨c,_,hx,_⟩ := odd_expansion D u v j
  rw [hj,hx,← hj,← pow_succ]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

lemma large_odd (B : ℕ) :
    ∃ u v : ℕ, u^2 = 1+3*v^2 ∧ Odd u ∧ B+1 ≤ v ∧ 0 < u := by
  induction B with
  | zero => exact ⟨7,4,by decide,⟨3,rfl⟩,by decide,by decide⟩
  | succ B ih =>
    obtain ⟨u,v,h,ho,hv,hu⟩ := ih
    refine ⟨7*u+3*4*v,4*u+7*v,norm_mul (by decide) h,?_,by omega,by omega⟩
    obtain ⟨j,hj⟩ := ho
    exact ⟨7*j+3+6*v,by omega⟩

end Steps.Spacing
