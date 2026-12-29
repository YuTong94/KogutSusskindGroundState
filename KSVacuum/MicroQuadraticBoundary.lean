import KSVacuum.MicroQuadraticElectric
import KSVacuum.MicroQuadraticEndpoint
import KSVacuum.MicroQuadraticUnique

/-!
# The periodic interpolation fits the differentiated two-endpoint problem
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

open Uneven.Slab.Elliptic.Exhaustion.Energy
open Haar.Forest.Rect.Mesh.MicroSlice
open scoped ENNReal

variable {T : ℕ} [NeZero T] {c : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def timeRestriction (f : ℝ → E) (h : Continuous f) : C(I,E) :=
  ⟨fun t => f t,h.comp continuous_subtypeVal⟩

theorem restricted_rate {f g : ℝ → E} (h : Continuous f) (k : Continuous g)
    (d : ∀ t, HasDerivAt f (g t) t) : Rate (timeRestriction f h) (timeRestriction g k) := by
  intro t
  refine (d (t:ℝ)).hasDerivWithinAt.congr_of_mem ?_ t.2
  intro x hx
  rw [extend,Set.projIcc_of_mem zero_le_one hx]
  rfl

variable (X : History T N M) (τ : ZMod T)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem acceleration_continuous (c : ℝ) : Continuous (electricAccel X τ c) := by
  have d := (Flow.generator (rectFrame T N M) 1 c (p := 2)).continuous.comp
    (Flow.continuous_inside (rectFrame T N M) 1 c X)
  refine continuous_pi fun e => ?_
  exact (lp.evalCLM ℂ (fun _ : Rect T N M => ℂ) 2 (τ,e.1)).continuous.comp
    ((continuous_apply (axis e.2)).comp d)

theorem periodic_boundary (hc : 0 < c) :
    ∃ P W Z, LinearBoundary c (fieldSlice X τ) (transportedEnd X τ) P W Z ∧
      (∀ t : I, P t = corrected X τ c t) ∧ (∀ t : I, W t = electric X τ c t) := by
  have p := continuous_iff_continuousAt.mpr fun t => (corrected_deriv X τ c t).continuousAt
  have w := continuous_iff_continuousAt.mpr fun t => (electric_deriv X τ c t).continuousAt
  have z := acceleration_continuous X τ c
  exact ⟨_,_,_,⟨corrected_zero X τ c,corrected_one X τ hc,
    restricted_rate p w (corrected_deriv X τ c),restricted_rate w z (electric_deriv X τ c),
    fun t e => electric_force X τ c t e⟩,fun _ => rfl,fun _ => rfl⟩

end KSVacuum.Physical.MicroEuler
