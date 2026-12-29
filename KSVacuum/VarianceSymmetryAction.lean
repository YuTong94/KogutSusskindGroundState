import KSVacuum.VarianceSymmetryRescale

/-!
# Exact change of scale in the action, including the scalar in the positive logarithm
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
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable (L j r : ℕ) (v : Energy.Lattice)
variable {d' : ℕ} {g' f' : Uneven.AxisMap d'} {c' : ℝ}
  (D' : Responses g' f' c') (z : ℝ)

/-- The finite-volume scalar after passing from the negative to the positive logarithm. -/
def extractedScalar (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (z : ℝ) :=
  Fintype.card P.Scalar / 2 * log (2*π*z) - P.cubicValue w α A γ J B D G 1 z

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t q₁ q₂ grid hc cells bB size

theorem scalar_sum :
    ∑ x, P.parentScalar w α A γ J B D G z x = -P.extractedScalar w α A γ J B D G z := by
  have a := P.physical_split 1 w s₀ p lγ t q₁ q₂ grid hc cells bB (trivial n m l) size
    (curvatureLimit_pos bB w α A γ J).le
  unfold parentScalar extractedScalar
  rw [sum_sub_distrib,← P.parent_gaussian,← a.parent_cubic,neg_sub]

include s₁

theorem parentTaylor_identity :
    P.parentTaylorValue w α A γ J B D G L z v V =
      P.parentScalar w α A γ J B D G z (project n m l v) +
      rootSeries D' (P.rescaledJets w α A γ J B D G L) (k*z) v V +
      ((k:ℝ)*z)⁻¹ * P.quadraticGap w α A γ J B D G L D' v V := by
  rw [parentTaylorValue,P.parentTaylor_leading V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L v z,
    P.parentTaylor_lower V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L v z,parentScalar,rootSeries,quadraticGap]
  ring

theorem parentTaylor_action :
    ∑ x : Vert n m l, P.parentTaylorValue w α A γ J B D G L z (root x) V =
      -P.extractedScalar w α A γ J B D G z +
      Series.action D' (P.rescaledJets w α A γ J B D G L) (k*z) V +
      ((k:ℝ)*z)⁻¹ * ∑ x : Vert n m l, P.quadraticGap w α A γ J B D G L D' (root x) V := by
  simp only [P.parentTaylor_identity V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L _ D' z,root_projects,
    sum_add_distrib,← mul_sum,P.scalar_sum w s₀ p lγ t q₁ q₂ grid hc cells bB size z,rootSeries_sum]

end KSVacuum.Haar.Forest.Rect.Mesh
