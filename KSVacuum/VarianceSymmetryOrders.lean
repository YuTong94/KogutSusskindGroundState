import KSVacuum.VarianceSymmetryCells
import KSVacuum.VarianceSymmetryHomotopy
import KSVacuum.VarianceRootParent

/-!
# The complete frame action at each physical parent cell
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart
open TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
open Perturbed.Variance
variable {k n m l N M T : ℕ}
variable (P : Mesh k N M T n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (w : Window k)
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (lγ : 0 < γ) (t : ClassicalSymmetry G) (s₁ : LowerSymmetry G)
variable {B β : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ)
  (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

/-- Order zero is the classical contribution. The first four positive
orders are the coefficients of powers zero through three of the variance. -/
def parentOrder (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) : ℕ → Vert n m l → ℝ
  | 0 => P.parentValue w α A γ J B D G V
  | j+1 => P.parentCoefficient w α A γ J B D G V j

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small
include s₁

theorem parentOrder_frame (j : ℕ) (hj : j ≤ 4) (v : Vert n m l) :
    P.parentOrder w α A γ J B D G V j v =
      P.parentOrder w α A γ J B D G (changeFrame V H) j v := by
  cases j with
  | zero => exact P.parentValue_frame H V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small v
  | succ j => exact P.parentCoefficient_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small j (by omega) v

theorem parentExpansion_frame (z : ℝ) (v : Vert n m l) :
    P.parentExpansion w α A γ J B D G V z v =
      P.parentExpansion w α A γ J B D G (changeFrame V H) z v := by
  rw [parentExpansion,parentExpansion,
    P.parentValue_frame H V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small,
    P.parentCubic_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small]

omit b₀ small in
theorem parentOrder_germ (j : ℕ) (hj : j ≤ 4) (v : Vert n m l) (h : GroupQ) :
    (fun X => P.parentOrder w α A γ J B D G (shiftedParent 1 X) j v) ∘ simultaneous h =ᶠ[𝓝 0]
      (fun X => P.parentOrder w α A γ J B D G (shiftedParent 1 X) j v) := by
  filter_upwards [identity_curvature_germ (n := n) (m := m) (l := l)
    (curvatureLimit_pos bB w α A γ J)] with X hx
  rw [Function.comp_apply,simultaneous_shift]
  exact (P.parentOrder_frame (fun _ => h⁻¹) _ w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB
    hx size le_rfl j hj v).symm

omit b₀ small in
theorem parentOrder_linear_zero (j : ℕ) (hj : j ≤ 4) (v : Vert n m l) :
    fderiv ℝ (fun X => P.parentOrder w α A γ J B D G (shiftedParent 1 X) j v) 0 = 0 :=
  invariant_fderiv_zero (P.parentOrder_germ w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size j hj v)

omit b₀ small in
theorem parentExpansion_linear_zero (z : ℝ) (v : Vert n m l) :
    fderiv ℝ (fun X => P.parentExpansion w α A γ J B D G (shiftedParent 1 X) z v) 0 = 0 :=
  gauge_fderiv_zero (fun W => P.parentExpansion w α A γ J B D G W z v)
    (curvatureLimit_pos bB w α A γ J)
    (fun H W b => P.parentExpansion_frame H W w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b size le_rfl z v)

end KSVacuum.Haar.Forest.Rect.Mesh
