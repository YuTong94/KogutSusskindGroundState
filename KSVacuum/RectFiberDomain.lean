import KSVacuum.RectFiberWindow
import KSVacuum.RectFiberReadback

/-!
# An admissible product of the regular parent set and a cube in the free variables
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable (L : Patch k)
open Atlas.ArrayChart
variable {δ d ε : ℝ} {y : P.Residual → Color}
open scoped ENNReal
open Set
variable (w : Window k) {φ : (Edge N M T → GroupQ) → ℝ≥0∞}

def domain := regular n m l w.parent ×ˢ coords w.free P.Residual

def sheet := P.branch w.star P.pivot P.origin (P.domain w)

theorem domain_meas : MeasurableSet (P.domain w) :=
  (regular_closed _).measurableSet.prod (coords_open _ _).measurableSet

theorem domain_fits : P.Admissible w.star P.pivot P.origin w.free (P.domain w) := by
  refine ⟨fun _ h => h.2,?_⟩
  rintro _ ⟨⟨B,y⟩,h,rfl⟩
  exact P.reference_near B w.star w.box.pos.le h.2 h.1 w.enough

theorem sheet_meas : MeasurableSet (P.sheet w) :=
  P.branch_meas w.star P.pivot P.origin w.box P.pivot_cont P.origin_cont.measurable
    (P.domain_meas w) (P.domain_fits w)

theorem sheet_forward {U : Edge N M T → GroupQ} (h : U ∈ P.sheet w) :
    (P.inverseData P.origin U).2 ∈ P.domain w ∧
    P.fiber (P.inverseData P.origin U).1 w.star P.pivot P.origin
      (P.inverseData P.origin U).2 = U :=
  P.fiber_inverse w.star _ _ w.box (P.domain_fits w) h

theorem sheet_back {z : (Edge n m l → GroupQ) × (P.Residual → Color)}
    (e : z ∈ P.domain w) :
    P.inverseData P.origin (P.fiber H w.star P.pivot P.origin z) = (H,z) :=
  P.inverse_fiber H w.star _ _ w.box (P.domain_fits w) e

theorem sheet_positive {z : (Edge n m l → GroupQ) × (P.Residual → Color)}
    (e : z ∈ P.domain w) :
    0 < P.jacobi w.star P.pivot P.origin z :=
  P.jacobi_pos w.star _ _ w.box (P.domain_fits w) e

end KSVacuum.Haar.Forest.Rect.Mesh
