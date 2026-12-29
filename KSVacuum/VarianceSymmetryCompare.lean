import KSVacuum.VarianceSymmetryParentTaylor

/-!
# Passing from an aligned exterior estimate and a Taylor estimate to one parent cell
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
variable (L j : ℕ) (v : Energy.Lattice) {C : ℝ}
variable (x : Vert n m l) {R : ℕ} {E : ℝ}
  (fit : FitsWindow n m l L) (inside : 2*L*δ ≤ cutRadius w α A γ J B)
  (depth : R < L)
  (outside : ∀ W, Curvature W (curvatureLimit w α A γ J B/2) →
    Agree x R (changeFrame V (align V x)) W →
    |P.parentOrder w α A γ J B D G (changeFrame V (align V x)) j x -
      P.parentOrder w α A γ J B D G W j x| ≤ E)
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small
include s₁ fit inside depth outside

theorem parentOrder_compare (hj : j ≤ 4) :
    |P.parentOrder w α A γ J B D G V j x -
      P.orderChart w α A γ J B D G j (root x) (boxAngles n m l (root x) L V)| ≤ E := by
  obtain ⟨a,b,_⟩ := boxAngles_chart (root x) V b₀ fit w inside
  rw [root_projects] at a b
  rw [P.parentOrder_frame (align V x) V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small j hj x,
    orderChart,b,root_projects]
  exact outside _ a (windowLinks_agree V x depth)

theorem parentTaylor_compare (hj : j ≤ 4)
    (localBound : |P.orderChart w α A γ J B D G j (root x) (boxAngles n m l (root x) L V) -
      P.parentTaylor w α A γ J B D G L j (root x) V| ≤ C) :
    |P.parentOrder w α A γ J B D G V j x - P.parentTaylor w α A γ J B D G L j (root x) V| ≤
      E + C :=
  (abs_sub_le _ _ _).trans (add_le_add
    (P.parentOrder_compare V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small
      L j x fit inside depth outside hj) localBound)

end KSVacuum.Haar.Forest.Rect.Mesh
