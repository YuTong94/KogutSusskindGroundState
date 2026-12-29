import KSVacuum.RectStarInverse

/-!
# Unique small analytic solution of the six normalized logarithmic output equations
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

open Atlas QuotientVolume.Star
variable {k : ℕ}
variable (C : Coeff k) (Y : Angles) (j : Fin 6) (z : Sample k)

theorem linear_injective (hk : 0 < k) :
    Function.Injective (linear k).toContinuousLinearMap := by
  have h : IsUnit (linear k).det := by
    rw [linear_det,isUnit_iff_ne_zero]
    positivity
  have e := (LinearMap.equivOfIsUnitDet h).injective
  rwa [← LinearEquiv.coe_toLinearMap,LinearMap.coe_equivOfIsUnitDet] at e

theorem inverse_system (hk : 0 < k) :
    ∃ solve, Branch (Function.uncurry (equation (k := k))) 1 0 solve :=
  implicit_branch _ _ _ (system_smooth hk) (equation_deriv hk) (linear_injective hk)

structure Solution (k : ℕ) (S : Coeff k → Angles) : Prop where
  center : S 1 = 0
  smooth : ContDiffAt ℝ ω S 1
  solves : ∀ᶠ C in 𝓝 (1 : Coeff k), equation C (S C) = 0
  unique : ∀ᶠ z : Coeff k × Angles in 𝓝 (1,0), equation z.1 z.2 = 0 → S z.1 = z.2

theorem local_solution (hk : 0 < k) : ∃ S, Solution k S := by
  obtain ⟨s,hs⟩ := inverse_system hk
  have c := hs.center
  have h := hs.smooth
  have r := hs.right
  simp only [Function.uncurry,zero_flat hk] at c h r
  refine ⟨fun C => s (C,0),c,?_,?_,?_⟩
  · exact h.comp (f := fun C => (C,0)) 1 (contDiffAt_id.prodMk contDiffAt_const)
  · have t : Tendsto (fun C : Coeff k => (C,(0 : Angles))) (𝓝 1) (𝓝 (1,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact t.eventually r
  · filter_upwards [hs.left] with z hz
    change s (z.1,equation z.1 z.2) = z.2 at hz
    intro e
    rwa [e] at hz

end KSVacuum.Haar.Forest.Rect.StarBlock
