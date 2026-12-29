import KSVacuum.MicroEulerAxes

/-!
# Angular kinetic energy and single-edge variations on the product group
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

abbrev State (N M : ℕ) := SpatialEdge N M → GroupQ

def actual (X : State N M) : RealField N M := reprQ ∘ X

def vary (X : State N M) (e : SpatialEdge N M) (i : Fin 3) (t : ℝ) :=
  actual (turnAt e i t X)

def basisAt (X : State N M) (e : SpatialEdge N M) (i : Fin 3) : RealField N M :=
  fun j => if j = e then Atlas.gen i * actual X e else 0

omit [NeZero N] [NeZero M] in
theorem actual_unit (X : State N M) (e : SpatialEdge N M) : ‖actual X e‖ = 1 :=
  repr_unit _

omit [NeZero N] [NeZero M] in
theorem vary_zero (X : State N M) (e : SpatialEdge N M) (i : Fin 3) :
    vary X e i 0 = actual X := by
  funext j
  by_cases b : j = e
  · subst j
    simp only [vary,actual,Function.comp_apply,turnAt_self,turn_zero]
  simp only [vary,actual,Function.comp_apply,turnAt_other b]

omit [NeZero N] [NeZero M] in
theorem vary_deriv (X : State N M) (e : SpatialEdge N M) (i : Fin 3) :
    HasDerivAt (vary X e i) (basisAt X e i) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases b : j = e
  · subst j
    simp only [vary,actual,Function.comp_apply,turnAt_self,basisAt,ite_true]
    exact turn_direction _ _
  simp only [vary,actual,Function.comp_apply,turnAt_other b,basisAt,ite_eq_right b]
  exact hasDerivAt_const ..

theorem momentum_at (w : RealField N M) (X : State N M) (e : SpatialEdge N M) (i : Fin 3) :
    momentum w (basisAt X e i) = 4 * ⟪w e,Atlas.gen i * actual X e⟫ := by
  rw [momentum,sum_eq_single e]
  · simp [basisAt]
  · intro j _ b
    simp [basisAt,b]
  simp

def angular (e : SpatialEdge N M) (i : Fin 3) (F : State N M → ℝ) (X : State N M) :=
  deriv (fun t => F (turnAt e i t X)) 0

def gradientPair (F G : State N M → ℝ) (X : State N M) :=
  ∑ e, ∑ i, angular e i F X * angular e i G X

end KSVacuum.Physical.MicroEuler
