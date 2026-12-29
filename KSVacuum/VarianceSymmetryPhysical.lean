import KSVacuum.VarianceSymmetryValues
import KSVacuum.VarianceSymmetryParents
import KSVacuum.VarianceRootChart

/-!
# Physical input assumptions suffice for gauge invariance at every rooted monomial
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

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small
open Perturbed.Variance.Roots
include s₁

theorem bulk_monomial_frame (j : P.BulkRoot) {s r : ℕ} (u : Term s r) (hr : r ≤ 3) :
    u.evaluate (P.bulkInputs w α A γ J B D G V) (P.bulkRootInputs w α A γ J B D G V j) =ᶠ[𝓝 0]
      u.evaluate (P.bulkInputs w α A γ J B D G (changeFrame V H))
        (P.bulkRootInputs w α A γ J B D G (changeFrame V H) j) ∘ P.colourFrame H := by
  have a := (P.physical_split (changeFrame V H) w s₀ p lγ t q₁ q₂ grid hc cells bB
    ((curvature_frame H).mpr b₀) size small).split
  have q : Orthogonal (P.colourFrame H) := P.orthogonal H
  exact q.term_germ (Split.data a) (Split.valid a j)
    (fun i _ => P.bulk_inputs_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small i)
    (P.root_inputs_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small j) u hr

theorem bulkRootCoefficient_frame (j : P.BulkRoot) (i : ℕ) (hi : i ≤ 3) :
    P.bulkRootCoefficient w α A γ J B D G V j i =
      P.bulkRootCoefficient w α A γ J B D G (changeFrame V H) j i :=
  P.root_coefficient_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small
    (P.physical_split V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small).split
    (P.physical_split (changeFrame V H) w s₀ p lγ t q₁ q₂ grid hc cells bB
      ((curvature_frame H).mpr b₀) size small).split j i hi

theorem bulkRootValue_frame (j : P.BulkRoot) (z : ℝ) :
    P.bulkRootValue w α A γ J B D G V j z =
      P.bulkRootValue w α A γ J B D G (changeFrame V H) j z :=
  P.root_value_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small
    (P.physical_split V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small).split
    (P.physical_split (changeFrame V H) w s₀ p lγ t q₁ q₂ grid hc cells bB
      ((curvature_frame H).mpr b₀) size small).split j z

omit b₀ small in
theorem bulkRootCoefficient_linear_zero (j : P.BulkRoot) (i : ℕ) (hi : i ≤ 3) :
    fderiv ℝ (fun X => P.bulkRootCoefficient w α A γ J B D G (shiftedParent 1 X) j i) 0 = 0 :=
  gauge_fderiv_zero (fun W => P.bulkRootCoefficient w α A γ J B D G W j i)
    (curvatureLimit_pos bB w α A γ J)
    (fun H W b => P.bulkRootCoefficient_frame H W w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b size le_rfl j i hi)

omit b₀ small in
theorem bulkRootValue_linear_zero (j : P.BulkRoot) (z : ℝ) :
    fderiv ℝ (fun X => P.bulkRootValue w α A γ J B D G (shiftedParent 1 X) j z) 0 = 0 :=
  gauge_fderiv_zero (fun W => P.bulkRootValue w α A γ J B D G W j z)
    (curvatureLimit_pos bB w α A γ J)
    (fun H W b => P.bulkRootValue_frame H W w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b size le_rfl j z)

end KSVacuum.Haar.Forest.Rect.Mesh
