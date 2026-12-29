import KSVacuum.VarianceSymmetryLinear
import KSVacuum.RectGaugeTensor
import KSVacuum.HessianChartBasis
import KSVacuum.RectJetLine

/-!
# Recovering Taylor tensors from independent parent link angles
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {I : Type}

/-- A missing link is held fixed at the identity. -/
def insertColour (e : Option I) (x : Color) : I → Color :=
  fun j => if e = some j then x else 0

theorem insert_none (x : Color) : insertColour (I := I) none x = 0 := by
  funext j
  simp [insertColour]

theorem insert_rotation (e : Option I) (x : Color) (h : GroupQ) :
    insertColour e (turn h x) = simultaneous h (insertColour e x) := by
  funext j
  simp only [insertColour,simultaneous_apply]
  split <;> simp

theorem insert_expansion (e : Option I) (x : Color) :
    ∑ a, x a • insertColour e (axis a) = insertColour e x := by
  funext j
  by_cases h : e = some j
  · simp only [Finset.sum_apply,Pi.smul_apply,insertColour,ite_eq_left h]
    exact Hessian.Coordinates.expand x
  simp [Finset.sum_apply,insertColour,h]

variable [Fintype I] (pick : Energy.Lattice → Index → Option I)
  (F : Energy.Lattice → (I → Color) → ℝ) (d : ℕ)

theorem insert_bound (e : Option I) (x : Color) : ‖insertColour e x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  by_cases h : e = some j <;> simp [insertColour,h]

/-- Normalized ordered Taylor coefficients at the identity. The projection
selects the finite link for a cover label, or excludes it from the chart. -/
def jetTensor : Coefficient d := fun v q =>
  iteratedFDeriv ℝ d (F v) 0 (fun i => insertColour (pick v (q i).1) (axis (q i).2)) /
    (d.factorial : ℝ)

theorem jetTensor_contract (v : Energy.Lattice) (e : Fin d → Index) (X : Fin d → Color) :
    colourSum (jetTensor pick F d) v e X =
      iteratedFDeriv ℝ d (F v) 0 (fun i => insertColour (pick v (e i)) (X i)) /
        (d.factorial : ℝ) := by
  let D := iteratedFDeriv ℝ d (F v) 0
  have a := D.map_sum (α := fun _ => Fin 3)
    (fun i c => X i c • insertColour (pick v (e i)) (axis c))
  simp only [insert_expansion] at a
  rw [a,Finset.sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [D.map_smul_univ (fun i => X i (r i))
    (fun i => insertColour (pick v (e i)) (axis (r i))),smul_eq_mul]
  change D (fun i => insertColour (pick v (e i)) (axis (r i))) / (d.factorial : ℝ) *
    (∏ i, X i (r i)) = _
  ring

end KSVacuum.Haar.Forest.Rect.Mesh
