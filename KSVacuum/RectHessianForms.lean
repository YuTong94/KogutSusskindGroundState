import KSVacuum.RectHessianCoordinates
import KSVacuum.HessianChartDerivative

/-!
# Actual classical and corrected actions in the coordinates of the Hessian theorem
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c B α γ J K C σ z R : ℝ}
  {D : Responses g f c} {H : Entries} (s : Series.Admissible H α C) (p : 0 < α)
  (a : Assignment D γ J K) (lγ : 0 < γ) (w : Window k)
  {V : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  (b : Curvature V w.parent) (h : P.bundle u ∈ coords w.free P.Residual)

def classical (w : Window k) (D : Responses g f c) (H : Entries) (σ : ℝ)
    (V : Edge n m l → GroupQ) :=
  fiberEnergy P w D H σ V ∘ P.bundle

def effective (w : Window k) (D : Responses g f c) (H : Entries) (z : ℝ)
    (V : Edge n m l → GroupQ) :=
  Jets.energy P w D H z V ∘ P.bundle

include s p a lγ b h

theorem classical_smooth (σ : ℝ) (r : ℕ) :
    ContDiffAt ℝ r (P.classical w D H σ V) u :=
  Jets.classical_family s p a lγ P w (V := fun _ => V) (y := P.bundle)
    (fun _ => .const _) (contDiffAt_pi.mp P.bundle.contDiff.contDiffAt) ⟨b,h⟩ σ r

theorem effective_smooth (z : ℝ) (r : ℕ) :
    ContDiffAt ℝ r (P.effective w D H z V) u :=
  Jets.energy_family s p a lγ P w (V := fun _ => V) (y := P.bundle)
    (fun _ => .const _) (contDiffAt_pi.mp P.bundle.contDiff.contDiffAt) ⟨b,h⟩ z r

theorem effective_derivatives (z : ℝ) :
    let F := P.effective w D H z V
    HasFDerivAt F (dual (force F u)) u ∧
      HasFDerivAt (force F) (linear (matrix F u)) u ∧ (matrix F u).IsHermitian := by
  have t := P.effective_smooth s p a lγ w b h z 2
  exact ⟨derivative (t.differentiableAt (by norm_num)),derivative_force t,symmetric t⟩

end KSVacuum.Haar.Forest.Rect.Mesh
