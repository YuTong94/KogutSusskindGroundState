import KSVacuum.WeakGaussianIsotropic
import KSVacuum.RectForceLinks
import KSVacuum.RectBlockLines

/-!
# Linearity and the uniform row norm of the actual free variation
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells

open Linearized
variable {d n m l N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh d N M T n m l) (w : Window d)

open Jets Filter Topology

variable (e : Edge N M T)

def derivative :=
  fderiv ℝ (fun u : P.Scalar → ℝ => reprQ (P.fields w 1 (P.bundle u) e)) 0

theorem derivative_bound :
    AtLink 1 0 (fun u : P.Scalar → ℝ => P.fields w 1 (P.bundle u) e) (motion w) :=
  P.free_rate w (jetBound w 1) (P.trivial_mem w).1
    (by rw [norm_zero]; exact w.core_pos.le) e

theorem derivative_eq (Y : P.Residual → Color) :
    derivative P w e (fun i => Y i.1 i.2) = Linearized.velocity P w Y e := by
  let u := fun i : P.Scalar => Y i.1 i.2
  have q := (hasDerivAt_id (0:ℝ)).smul_const u
  simp only [id_eq,one_smul] at q
  have a := (derivative_bound P w e).smooth.differentiableAt (by norm_num)
  exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 q (zero_smul ℝ u).symm).unique
    ((Linearized.curve_tangent P w Y).rate e)

theorem velocity_bound (Y : P.Residual → Color) :
    ‖Linearized.velocity P w Y e‖ ≤ motion w * ‖Y‖ := by
  have q := (derivative_bound P w e).bound 1 le_rfl
  rw [norm_iteratedFDeriv_one,one_mul,pow_one] at q
  rw [← derivative_eq]
  conv_rhs => rhs; rw [show ‖Y‖ = ‖fun i : P.Scalar => Y i.1 i.2‖ from
    P.bundle_norm (fun i => Y i.1 i.2)]
  exact ((derivative P w e).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right q (norm_nonneg _))

def channel : (P.Residual → Color) →ₗ[ℝ] Color where
  toFun Y := colour (Linearized.velocity P w Y e)
  map_add' Y Z := by
    funext i
    rw [← derivative_eq,← derivative_eq,← derivative_eq]
    change colour (derivative P w e
      ((fun i => Y i.1 i.2) + fun i => Z i.1 i.2)) i = _
    rw [map_add,colour_add]
    rfl
  map_smul' c Y := by
    funext i
    rw [← derivative_eq,← derivative_eq]
    change colourLinear i (derivative P w e (c • fun i => Y i.1 i.2)) = _
    rw [map_smul,map_smul]
    rfl

end Cells

end KSVacuum.Weak.Gaussian
