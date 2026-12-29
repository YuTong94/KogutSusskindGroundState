import KSVacuum.RectFamilyInverse
import KSVacuum.RectStarDensity

/-!
# Smoothness of the full normalized Jacobian and its logarithm
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect

open Atlas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
  {U V : E → GroupQ}

private theorem product_smooth {I : Type} {d : ℕ∞ω} (S : Finset I) {f : E → I → ℝ}
    (h : ∀ i, ContDiffAt ℝ d (fun x => f x i) z) :
    ContDiffAt ℝ d (fun x => ∏ i ∈ S, f x i) z := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact contDiffAt_const
  | @insert i S u ih =>
    simp only [Finset.prod_insert u]
    exact (h i).mul ih

variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
  (v : Vert n m l) (p : Port)
open StarBlock Atlas.ArrayChart
namespace Mesh
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable {B : E → Edge n m l → GroupQ} (hb : ∀ e, FamilyAt z (fun t => B t e))
  {y : E → P.Residual → Color} (hy : ∀ e, ContDiffAt ℝ ω (fun t => y t e) z)
  (s : P.Star) (j : Fin 6) (q : Sample k) (w : Window k)
variable (d₀ : (B z,y z) ∈ P.domain w)

include hb hy d₀

theorem density_family (q : ℕ) :
    ContDiffAt ℝ q (fun t => P.jacobi w.star P.pivot P.origin (B t,y t)) z := by
  simp_rw [P.jacobi_factors]
  apply ContDiffAt.mul
  · apply product_smooth
    intro s
    exact ((factorOn_smooth _ _ (P.parameters_bound s w d₀)).comp z
      (g := factorOn w.star) (f := fun t => P.parameters s (B t) (y t))
      (P.parameters_family hb hy s)).of_le (by simp)
  apply product_smooth
  intro e
  have h (v : Color) : freeFactor v = haarJac w.free v :=
    (ExponentialDensity.formula _ w.box).symm
  simp_rw [h]
  exact (haarJac_smooth w.free q).contDiffAt.comp z
    (g := haarJac w.free) (f := fun t => y t e) ((hy e).of_le (by simp))

theorem log_density_family (q : ℕ) :
    ContDiffAt ℝ q (fun t => Real.log (P.jacobi w.star P.pivot P.origin (B t,y t))) z :=
  (P.density_family hb hy w d₀ q).log (P.sheet_positive w d₀).ne'

end Mesh

end KSVacuum.Haar.Forest.Rect
