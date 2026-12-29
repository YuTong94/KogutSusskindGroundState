import KSVacuum.RectHomotopyAssigned
import KSVacuum.RectMarginRates

/-!
# Compatible child and parent responses for the first and all later transitions
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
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

/-- The two infinite grids in an actual rectangular transition. -/
structure GridStep (P : Mesh k N M T n m l) {r d : ℕ}
    (g f : AxisMap r) (u v : AxisMap d) (X Y : ℕ) [NeZero X] [NeZero Y] (c B β : ℝ) : Prop where
  input : P.StepData g f X Y c B β
  quotient : PeriodicGrid.Family u v n m X Y c B β
  cover : CompleteGrid u v c B β
  test : Testable u v
  east : Cascade u g P.east.axis
  north : Cascade v f P.north.axis

variable (h : Ordinary P.east) (d : Ordinary P.north)
  (s : ∀ τ, P.time.axis.t τ = τ*k) (sz : T = l*k)
include h d s sz hc sf r₀ small

omit [NeZero l] [NeZero T] in
theorem first_grid :
    P.GridStep identityAxis identityAxis ((patternOf P.east).axis one_pos)
      ((patternOf P.north).axis one_pos) N M c B β := by
  exact ⟨P.first_step hc sf r₀ small h d s sz,
    PeriodicGrid.pattern_family hc sf r₀ small _ _ one_pos (pattern_period P.east) (pattern_period P.north),
    complete_word _ _ one_pos hc sf r₀ small,testable_word _ _ one_pos,
    first_coupling P.east h,first_coupling P.north d⟩

omit [NeZero l] [NeZero T] in
include e₀ e₁ in
theorem next_grid (ax : ∀ i : ℤ, P.east.axis.t i = i*k)
    (ay : ∀ i : ℤ, P.north.axis.t i = i*k) (z : 0 < k*b) :
    P.GridStep (u.axis hb) (v.axis hb) (u.axis z) (v.axis z) X Y c B β := by
  let : NeZero (k*b) := ⟨z.ne'⟩
  exact ⟨P.later_step hc sf r₀ small u v hb e₀ e₁ h d s sz ax ay,
    PeriodicGrid.pattern_family hc sf r₀ small u v z
      (next_period u e₀ P.east ax) (next_period v e₁ P.north ay),
    complete_word _ _ z hc sf r₀ small,testable_word _ _ z,
    next_coupling u hb P.east ax h z,next_coupling v hb P.north ay d z⟩

end KSVacuum.Haar.Forest.Rect.Mesh
