import KSVacuum.WeakMaxwellPolynomial
import KSVacuum.WeakMaxwellMinimum

/-!
# A linear minimizing section for every fixed temporal holonomy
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
open Linearized QuotientVolume
variable [NeZero N] [NeZero T] (Ω : GroupQ) (a : Fin 3) (v : Energy.Lattice)
variable {r : ℕ} {u v : Uneven.AxisMap r} {E : Responses u v c} {C : ℝ}
variable [NeZero n] [NeZero l] {P : Mesh k N N T n n l} (s : PeriodicStep P D E C)

def excess (P : Mesh k N N T n n l) (D : Responses g f c) (E : Responses u v c)
    (Ω : GroupQ) (X : Circle.Data N T) :=
  (k:ℝ)*circleCost D Ω X - circleCost E Ω (readCircle P Ω X)

include s

theorem PeriodicStep.excess_nonneg (X : Circle.Data N T) : 0 ≤ excess P D E Ω X := by
  rw [excess,circleCost,circleCost,fromCircle_read]
  exact sub_nonneg.mpr (s.lower_twist Ω _ (fromCircle_skew X))

theorem PeriodicStep.excess_line : QuadraticLine (excess P D E Ω) := by
  intro X Y t
  simp only [excess,readCircle_add,readCircle_scalar,cost_line Ω s.child X Y t,
    cost_line Ω s.parent (readCircle P Ω X) (readCircle P Ω Y) t]
  ring

theorem PeriodicStep.select :
    ∃ f : Circle.Data n l →ₗ[ℝ] Circle.Data N T,
      ∀ y, readCircle P Ω (f y) = y ∧ excess P D E Ω (f y) = 0 := by
  apply (s.excess_line Ω).select (s.excess_nonneg Ω) (readLinear P Ω)
  intro y
  obtain ⟨X,a,e⟩ := (s.circle_minimum Ω y).1
  change readCircle P Ω X = y at a
  refine ⟨X,a,?_⟩
  rw [excess,a]
  exact sub_eq_zero.mpr e

theorem PeriodicStep.equal_energy {X : Circle.Data N T} (p : excess P D E Ω X = 0)
    {Z : Circle.Data N T} (z : readCircle P Ω Z = 0) :
    (k:ℝ)*circleCost D Ω (X+Z) =
      circleCost E Ω (readCircle P Ω X) + (k:ℝ)*circleCost D Ω Z := by
  have a := (s.excess_line Ω).translate (s.excess_nonneg Ω) p Z
  rw [add_comm,excess,excess,readCircle_add,z,add_zero,(cost_line Ω s.parent).zero] at a
  linarith only [a]

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
