import KSVacuum.RectNeumannRemote
import KSVacuum.NeumannBandRates
import KSVacuum.RectBulkEstimate

/-!
# A single centered scalar box for the effective potential and its stationary field
-/

noncomputable section
open Filter Topology Metric
open scoped Classical ContDiff NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Hessian Hessian.Coordinates Atlas Real
variable {k n m l N M T : ℕ}
variable {P : Mesh k N M T n m l}
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable {w : Window k} {α C R D : ℝ} {i : P.Scalar} {S : ℕ}
  {V W : Edge n m l → GroupQ}
open Linearized
variable {A B γ J z ρ : ℝ}

attribute [local irreducible] freeRadius rowCost totalCost variationBound
theorem cube_below_free (w : Window k) (α A γ J : ℝ) (b : 0 < B) :
    cubeRadius w α A γ J B < freeRadius w α A γ J B := by
  have q := free_pos b w α A γ J
  rw [cubeRadius,sampleRadius]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right integration_le (by norm_num)) ?_
  linarith only [q]

attribute [local irreducible] cubeRadius

namespace Band

/-- Both the reference measure and its two strict restrictions use this box. -/
structure Field (P : Mesh k N M T n m l) [NeZero n] [NeZero m] [NeZero l]
    [NeZero N] [NeZero M] [NeZero T]
    (w : Window k) (V : Edge n m l → GroupQ) (z ρ α c M : ℝ)
    (F : (P.Scalar → ℝ) → ℝ) (D : Neumann.Box P.Scalar) where
  Q : Neumann.Potential P.Scalar
  x : P.Scalar → ℝ
  model : Neumann.Presents D Q F
  regular : Neumann.Regular D Q P.scalarGrid α c M
  stationary : Neumann.Center D Q x
  interior : closedBall x (Cube.width (tubeWidth w ρ) z) ⊆ P.tube w V (threshold ρ z)
  inBox : P.tube w V (threshold ρ z) ⊆ D.carrier
  outer : P.tube w V (threshold ρ z) ⊆ closedBall 0 (angleCost k * threshold ρ z)

variable {F : (P.Scalar → ℝ) → ℝ}

theorem present_field (u : 0 < z) (v : 0 < ρ) (b : 0 < B)
    (a : 0 < cubeRadius w α A γ J B)
    (h : Well P.scalarGrid (2*min α γ) (gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) (variationBound w α A γ J) 3 F)
    (i : P.Enclosed w V (freeRadius w α A γ J B) (threshold ρ z)
      (P.stationaryAt w α A γ J B F))
    (t : angleCost k * threshold ρ z ≤ cubeRadius w α A γ J B) :
    Nonempty (Field P w V z ρ (2*min α γ) (gapConstant k B) (rowCost w α A γ J)
      F (Neumann.centeredBox P.Scalar a)) := by
  let x := P.stationaryAt w α A γ J B F
  have q := cube_below_free w α A γ J b
  obtain ⟨Q,d⟩ := Neumann.present a q h.smooth
  have j := i.2.1.trans (closedBall_subset_closedBall t)
  have r := mul_pos (half_pos (ballSlope_pos w)) (threshold_pos v u)
  have y := i.1 (mem_closedBall_self r.le)
  refine ⟨⟨Q,x,d,d.regular h q.le,d.center ?_ h.stationary,?_,?_,i.2.1⟩⟩
  · rw [Neumann.centered_carrier]
    exact j y
  · change closedBall x (Perturbed.width (tubeWidth w ρ) z) ⊆ _
    rw [tubeWidth_eq]
    exact i.1
  rw [Neumann.centered_carrier]
  exact j

end Band

end KSVacuum.Haar.Forest.Rect.Mesh
