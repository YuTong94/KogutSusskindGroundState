import KSVacuum.RectFiberDerivative

/-!
# The reserved part of the product volume factor in the moving frames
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

theorem variation_smooth (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius) :
    ContDiffAt ℝ ω (P.variation B X Y R H) 0 := by
  apply ContDiffAt.congr_of_eventuallyEq _ (P.moving_system B X Y R H L h b)
  apply contDiffAt_pi.mpr
  intro s
  let C := recenter (P.coefficients B X R s) (Y s)
  have a : Good C 0 := (L.moving _ _ (h s) (b s)).self_of_nhds
  have c : ContDiffAt ℝ ω (fun Z : P.Star → Angles => Z s) 0 := by fun_prop
  exact a.smooth.comp (f := fun Z : P.Star → Angles => (C,Z s)) 0 (contDiffAt_const.prodMk c)

theorem variation_pos (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius) :
    0 < (fderiv ℝ (P.variation B X Y R H) 0).det := by
  rw [P.variation_det B X Y R H L h b]
  exact Finset.prod_pos fun s _ => (L.regular _ _ (h s) (b s)).positive

def reservedWeight := ∏ s, |jac (recenter (P.coefficients B X R s) (Y s))|⁻¹

theorem reserved_volume (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius) :
    |(fderiv ℝ (P.variation B X Y R H) 0).det|⁻¹ = P.reservedWeight B X Y R := by
  rw [P.variation_det B X Y R H L h b,reservedWeight,Finset.abs_prod,Finset.prod_inv_distrib]

theorem weight_pos (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius) :
    0 < P.reservedWeight B X Y R := by
  exact Finset.prod_pos fun s _ => inv_pos.mpr (abs_pos.mpr (L.regular _ _ (h s) (b s)).positive.ne')

theorem weight_log (h : P.Nearby B X R L) (b : ∀ s, ‖Y s‖ ≤ L.radius) :
    Real.log (P.reservedWeight B X Y R) =
      - ∑ s, Real.log |jac (recenter (P.coefficients B X R s) (Y s))| := by
  unfold reservedWeight
  rw [Real.log_prod (fun s _ => inv_ne_zero (abs_ne_zero.mpr
    (L.regular _ _ (h s) (b s)).positive.ne'))]
  simp only [Real.log_inv,Finset.sum_neg_distrib]

end KSVacuum.Haar.Forest.Rect.Mesh
