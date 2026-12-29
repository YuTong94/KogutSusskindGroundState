import KSVacuum.MicroCovarianceDirection
import KSVacuum.MicroTransportAlgebra

/-!
# Differentiating covariant scalar functions and covectors along physical angular paths
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace FrameShift

variable (R : FrameShift N M)
variable {r s : ℝ} {X Y : State N M}

variable {f g : Source N M}

/-- The two functions agree at corresponding physical points of the tube. -/
def Covariant (R : FrameShift N M) (r : ℝ) (f g : Source N M) : Prop :=
  ∀ ⦃s : ℝ⦄ ⦃X Y : State N M⦄, Tube r s X Y →
    f (stateData X Y s) = g (stateData (R.act X) (R.act Y) s)

theorem turned_value (h : Tube r s X Y) (b : RealSource r g)
    (e : SpatialEdge N M) (i : Fin 3) :
    HasDerivAt (fun t => g (stateData (R.act X) (R.act (turnAt (R.edge e) i t Y)) s))
      (mix (R.basis e.1) i fun j => angularC e j g (stateData (R.act X) (R.act Y) s)) 0 := by
  have y := ((b (R.tube h)).1.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have d := y.comp_hasDerivAt_of_eq (0:ℝ) (R.turned X Y s e i) (by rw [Barrier.turnAt_zero])
  apply d.congr_deriv
  rw [map_sum]
  exact sum_congr rfl fun j _ => by
    rw [map_smul,← Complex.coe_smul,smul_eq_mul]
    rfl

variable {R}

theorem Covariant.angular (q : R.Covariant r f g) (a : RealSource r f) (b : RealSource r g)
    (h : Tube r s X Y) (e : SpatialEdge N M) (i : Fin 3) :
    angularC (R.edge e) i f (stateData X Y s) =
      mix (R.basis e.1) i fun j => angularC e j g (stateData (R.act X) (R.act Y) s) := by
  have t := angularC_deriv (a h).1 (R.edge e) i
  exact t.unique ((R.turned_value h b e i).congr_of_eventuallyEq
    ((h.turn (R.edge e) i).mono fun _ z => q z))

theorem Covariant.mixed {G : Fin 3 → Source N M} (a : RealSource r f)
    (b : ∀ j, RealSource r (G j)) (e : SpatialEdge N M) (i : Fin 3)
    (q : R.Covariant r f (fun x => mix (R.basis e.1) i fun j => G j x))
    (h : Tube r s X Y) :
    angularC (R.edge e) i f (stateData X Y s) =
      mix (R.basis e.1) i fun j =>
        mix (R.basis e.1) i fun k => angularC e k (G j) (stateData (R.act X) (R.act Y) s) := by
  have d (j : Fin 3) := (R.turned_value h (b j) e i).const_mul (rotation (R.basis e.1) i j : ℂ)
  have m := HasDerivAt.fun_sum (u := univ) (fun j _ => d j)
  exact (angularC_deriv (a h).1 (R.edge e) i).unique
    (m.congr_of_eventuallyEq ((h.turn (R.edge e) i).mono fun _ z => q z))

end FrameShift

end KSVacuum.Physical.MicroEuler
