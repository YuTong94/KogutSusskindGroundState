import KSVacuum.RectMarginIteration

/-!
# Joint finite and cover inputs for a microscopic or subsequent step
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k n m l N M T X Y r b : ℕ}
  (P : Mesh k N M T n m l)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable [NeZero b] [NeZero X] [NeZero Y]
  (u v : Pattern r) (hb : 0 < b)
  (e₀ : ∀ i : ℤ, u.p (i+b*N) = u.p i + X)
  (e₁ : ∀ i : ℤ, v.p (i+b*M) = v.p i + Y)

structure StepData (P : Mesh k N M T n m l) {r : ℕ} (g f : AxisMap r)
    (X Y : ℕ) [NeZero X] [NeZero Y] (c B β : ℝ) : Prop where
  grids : P.Successor g f X Y c B β
  cover : CompleteGrid g f c B β
  test : Testable g f
  aspect : 0 < c
  scale_bound : scale c ≤ B
  rate : Elliptic.Rate B β

variable (h : Ordinary P.east) (d : Ordinary P.north)
  (s : ∀ τ, P.time.axis.t τ = τ*k) (sz : T = l*k)
include h d s sz hc sf r₀ small

omit [NeZero l] [NeZero T] in
theorem first_step : P.StepData identityAxis identityAxis N M c B β :=
  ⟨P.first_successor hc sf r₀ small h d s sz,
    complete_unit hc sf r₀ small,testable_unit,hc,sf,r₀⟩

omit [NeZero l] [NeZero T] in
include e₀ e₁ in
theorem later_step (ax : ∀ i : ℤ, P.east.axis.t i = i*k)
    (ay : ∀ i : ℤ, P.north.axis.t i = i*k) :
    P.StepData (u.axis hb) (v.axis hb) X Y c B β :=
  ⟨P.later_successor hc sf r₀ small u v hb e₀ e₁ h d s sz ax ay,
    complete_word u v hb hc sf r₀ small,testable_word u v hb,hc,sf,r₀⟩

end KSVacuum.Haar.Forest.Rect.Mesh
