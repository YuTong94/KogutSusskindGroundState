import KSVacuum.WeakMaxwellDescent
import KSVacuum.WeakMaxwellPeriodicLower

/-!
# A bounded representative attaining the exact cell assignment on a finite-order twist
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
variable {P : Mesh k N M T n m l}
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
open Linearized
variable (s : PeriodicStep P D E C)

/-- The readout is exact and the cost is assigned separately at every parent cell. -/
def Attained (P : Mesh k N M T n m l) (D : Responses g f c) (E : Responses u v c)
    (C : ℝ) (Ω : GroupQ) (Y : Edge n m l → ℍ) (A : Edge N M T → ℍ) : Prop :=
  Linearized.Skew A ∧ read P Ω A = Y ∧ ‖A‖ ≤ C * ‖Y‖ ∧
    ∀ x, (k:ℝ) * P.gather (bill D Ω A) x = bill E Ω Y x

variable {q : ℕ} [NeZero q] {Ω : GroupQ} (h : Ω ^ q = 1)
  (Y : Edge n m l → ℍ) (sk : Linearized.Skew Y)

include s h sk

theorem PeriodicStep.mean_least (A : Edge N M (T*q) → ℍ)
    (a : LeastLift (cycleMesh P q) D (colourField (inflate q Ω Y)) A) :
    LeastLift (cycleMesh P q) D (colourField (inflate q Ω Y)) (orbitMean T Ω A) := by
  have r := a.2.1
  rw [imaginary_colourField _ (inflate_skew sk)] at r
  refine ⟨mean_skew T Ω A a.1,?_,fun W hw w => (mean_total T Ω A s.child a.1).trans
    (a.2.2 W hw w)⟩
  rw [mean_read P h r,imaginary_colourField _ (inflate_skew sk)]

theorem PeriodicStep.closed_attained : ∃ A, Attained P D E C Ω Y A := by
  obtain ⟨A,a,b⟩ := s.lift q (inflate q Ω Y) (inflate_skew sk)
  have r := a.2.1
  rw [imaginary_colourField _ (inflate_skew sk)] at r
  let Z := downstairs T Ω A
  have z : Linearized.Skew Z := downstairs_skew T Ω A a.1
  refine ⟨Z,z,downstairs_read P h r,(downstairs_bound T Ω A).trans
    (b.trans (mul_le_mul_of_nonneg_left (inflate_bound Y) s.price)),fun x => ?_⟩
  let y := project n m (l*q) (root x)
  have u : (clocks n m l q).vertex y = x :=
    ((clocks n m l q).vertex_project (root x)).trans (root_projects x)
  have t := s.mean_least h Y sk A a
  rw [← lift_downstairs T Ω A h] at t
  have w := s.assign q _ _ (inflate_skew sk) t y
  rwa [periodic_gather P h s.child z,periodic_charge h s.parent sk,u] at w

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
