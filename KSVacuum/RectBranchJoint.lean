import KSVacuum.RectResponseCovariance
import KSVacuum.HessianChartSensitivity

/-!
# Smooth actions in the product of a moving parent chart and the free cube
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

theorem parent_chart (e : Edge n m l) :
    FamilyAt ((X₀,u) : P.Joint) (fun t => shiftedParent V t.1 e) := by
  have f : ContDiffAt ℝ ω (fun t : P.Joint => t.1 e) (X₀,u) :=
    contDiffAt_pi.mp contDiffAt_fst e
  exact (FamilyAt.rotation f).mul (.const _)

theorem free_chart (e : P.Residual) :
    ContDiffAt ℝ ω (fun t : P.Joint => P.bundle t.2 e) (X₀,u) :=
  contDiffAt_pi.mp (P.bundle.contDiff.contDiffAt.comp (X₀,u) contDiffAt_snd) e

variable (hu : ‖u‖ ≤ w.core)
include s₀ p a₀ lγ b hu

theorem joint_classical (σ : ℝ) (r : ℕ) :
    ContDiffAt ℝ r (Function.uncurry (fun X => P.classical w D G σ (shiftedParent V X)))
      (0,u) := by
  have v : Curvature (shiftedParent V 0) w.parent := by simpa using b
  exact Jets.classical_family s₀ p a₀ lγ P w
    (V := fun t : P.Joint => shiftedParent V t.1) (y := fun t => P.bundle t.2)
    (P.parent_chart V u) (P.free_chart u) ⟨v,P.in_cube w hu⟩ σ r

theorem joint_effective (z : ℝ) (r : ℕ) :
    ContDiffAt ℝ r (Function.uncurry (fun X => P.effective w D G z (shiftedParent V X)))
      (0,u) := by
  have v : Curvature (shiftedParent V 0) w.parent := by simpa using b
  exact Jets.energy_family s₀ p a₀ lγ P w
    (V := fun t : P.Joint => shiftedParent V t.1) (y := fun t => P.bundle t.2)
    (P.parent_chart V u) (P.free_chart u) ⟨v,P.in_cube w hu⟩ z r

end KSVacuum.Haar.Forest.Rect.Mesh
