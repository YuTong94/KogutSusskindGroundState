import KSVacuum.WeakMaxwellCopies
import KSVacuum.WeakMaxwellAverage
import KSVacuum.RectHomotopyScale

/-!
# Exact finite-volume minima and their assigned cells on all time repeats
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c γ J K B β : ℝ} {D : Responses g f c}
variable {r : ℕ} {u v : Uneven.AxisMap r} {E : Responses u v c} {C : ℝ}
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
open Linearized

structure PeriodicStep (P : Mesh k N M T n m l) (D : Responses g f c)
    (E : Responses u v c) (C : ℝ) : Prop where
  child : Valid D N M
  parent : Valid E n m
  price : 0 ≤ C
  lift : ∀ (q : ℕ) [NeZero q] (Y : Edge n m (l*q) → ℍ), Linearized.Skew Y →
    ∃ A, LeastLift (cycleMesh P q) D (colourField Y) A ∧ ‖A‖ ≤ C * ‖Y‖
  assign : ∀ (q : ℕ) [NeZero q] (Y : Edge n m (l*q) → ℍ) (A : Edge N M (T*q) → ℍ),
    Linearized.Skew Y → LeastLift (cycleMesh P q) D (colourField Y) A → ∀ y,
    k * (cycleMesh P q).parentQuadratic D A y = Mesh.childQuadratic E Y y

variable (P : Mesh k N M T n m l)
variable {q : ℕ} {Ω : GroupQ} (h : Ω^q = 1)
variable [NeZero q]

include h
theorem periodic_total (s : Valid D N M) {A : Edge N M T → ℍ} (sk : Linearized.Skew A) :
    leading D (inflate q Ω A) = (cycled P q).degree * total D Ω A := by
  rw [← total_one,total,total,← (cycled P q).child_sum]
  exact sum_congr rfl fun x _ => (bill_one _ _ x).trans (periodic_charge h s sk x)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem periodic_parent (s : Valid E n m) {Y : Edge n m l → ℍ} (sk : Linearized.Skew Y) :
    leading E (inflate q Ω Y) = (cycled P q).degree * total E Ω Y := by
  rw [← total_one,total,total,← (cycled P q).parent_sum]
  exact sum_congr rfl fun x _ => (bill_one _ _ x).trans (periodic_charge h s sk x)

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
