import KSVacuum.MicroEulerSigma

/-!
# Terminal momentum of the squared distance
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}

variable {ν : Charges N M} (h : Near r (actual X) (actual Y) ν) (u : Short r)
include h

theorem Near.rotations (e : SpatialEdge N M) (i : Fin 3) :
    ∀ᶠ t in 𝓝 (0:ℝ), Near r (actual X) (vary Y e i t) 0 := by
  have j : Near r (actual X) (vary Y e i 0) (uniform N M 0) := by
    rw [vary_zero]
    exact h.free
  exact Near.eventually (b := fun _ => 0) j (vary_deriv Y e i)
    (hasDerivAt_const 0 0) (Eventually.of_forall fun _ => actual_unit _)

include u

theorem Near.sigma_deriv (e : SpatialEdge N M) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => sigma X (turnAt e i t Y))
      (4 * ⟪freeSpeed X Y 1 e,Atlas.gen i * actual Y e⟫) 0 := by
  have j : Near r (actual X) (vary Y e i 0) (uniform N M 0) := by
    rw [vary_zero]
    exact h.free
  have p := Near.first_variation (b := fun _ => 0) j (vary_deriv Y e i)
    (hasDerivAt_const 0 0) (Eventually.of_forall fun _ => actual_unit _) u le_rfl
  have w : uniform N M 0 = 0 := rfl
  simp only [zero_mul,add_zero,vary_zero,w,h.free_arc.2,momentum_at] at p
  refine p.congr_of_eventuallyEq ?_
  filter_upwards [h.rotations e i] with t ht
  exact (Near.free_cost (Y := turnAt e i t Y) ht u).symm

theorem Near.sigma_angular (e : SpatialEdge N M) (i : Fin 3) :
    angular e i (sigma X) Y = 4 * ⟪freeSpeed X Y 1 e,Atlas.gen i * actual Y e⟫ :=
  (h.sigma_deriv u e i).deriv

end KSVacuum.Physical.MicroEuler
