import KSVacuum.RectBranchNeighborhood

/-!
# Implicit differentiation of the two stationary maps in the parent exponential chart
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (hσ : |σ| ≤ 1) {L R ε : ℝ}
  (T₀ : P.Scalar → Vert n m l → GroupQ) (e₀ : 0 ≤ ε)
variable {B β z E : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
variable {X₀ : Edge n m l → Color}
variable (strict : δ < curvatureLimit w α A γ J B)

include s₀ p lγ cells bB b₀ size strict t q₁ q₂ grid hc

include hσ in
theorem classical_branch :
    SmoothBranch (freeRadius w α A γ J B)
      (fun X => P.classical w D G σ (shiftedParent V X)) 0 := by
  have y := P.classical_neighborhood V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size strict
  apply smooth_branch (free_pos bB w α A γ J) y
  intro r
  have v := y.self_of_nhds.basin.mem
  rw [mem_closedBall,dist_zero_right] at v
  have h := b₀.mono (strict.le.trans (curvatureLimit_le _ _ _ _ _ _))
  exact P.joint_classical V w s₀ p cells lγ h _ (v.trans (below_core ..)) σ r

theorem effective_branch (e : z ≠ 0) (dz : |z| ≤ zLimit w α A γ J B) :
    SmoothBranch (freeRadius w α A γ J B)
      (fun X => P.effective w D G z (shiftedParent V X)) 0 := by
  have y := P.effective_neighborhood V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size strict e dz
  apply smooth_branch (free_pos bB w α A γ J) y
  intro r
  have v := y.self_of_nhds.basin.mem
  rw [mem_closedBall,dist_zero_right] at v
  have h := b₀.mono (strict.le.trans (curvatureLimit_le _ _ _ _ _ _))
  exact P.joint_effective V w s₀ p cells lγ h _ (v.trans (below_core ..)) z r

end KSVacuum.Haar.Forest.Rect.Mesh
