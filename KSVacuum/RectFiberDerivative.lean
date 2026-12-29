import KSVacuum.RectFiberMoving

/-!
# Block diagonal derivative with respect to simultaneous perturbations of the actual links
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable (L : Patch k)

def starDerivative (s : P.Star) := derivative (recenter (P.coefficients B X R s) (Y s))

def fullDerivative : (P.Star → Angles) →L[ℝ] (P.Star → Angles) :=
  ContinuousLinearMap.pi fun s => (P.starDerivative B X Y R s).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P.Star => Angles) s)

theorem star_deriv (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius) :
    HasFDerivAt (equation (recenter (P.coefficients B X R s) (Y s)))
      (P.starDerivative B X Y R s) 0 := by
  let C := recenter (P.coefficients B X R s) (Y s)
  have h' : Good C 0 := (L.moving _ _ (h s) (b s)).self_of_nhds
  have t : ContDiffAt ℝ ω (equation C) 0 :=
    h'.smooth.comp (f := fun z => (C,z)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  exact (t.differentiableAt (by simp)).hasFDerivAt

theorem variation_deriv (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius) :
    HasFDerivAt (P.variation B X Y R H) (P.fullDerivative B X Y R) 0 := by
  apply HasFDerivAt.congr_of_eventuallyEq _ (P.moving_system B X Y R H L h b)
  exact hasFDerivAt_pi.mpr fun s =>
    (P.star_deriv s B X Y R L h b).comp (f := fun Z : P.Star → Angles => Z s) 0
      (hasFDerivAt_apply s 0)

theorem variation_det (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius) :
    (fderiv ℝ (P.variation B X Y R H) 0).det =
      ∏ s, jac (recenter (P.coefficients B X R s) (Y s)) := by
  rw [(P.variation_deriv B X Y R H L h b).fderiv]
  exact LinearMap.det_pi (fun s => (P.starDerivative B X Y R s).toLinearMap)

end KSVacuum.Haar.Forest.Rect.Mesh
