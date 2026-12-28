import KSVacuum.CurveLift
import KSVacuum.PhysicalGradient

/-!
# Smooth insertion of the manuscript pin in the two gauge sectors
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector}
open Scalar


open scoped Quaternion
variable (hn : 0 < N) (hm : 1 < m) (x δ α : ℝ)

def latticeField (U : Config N) : Lattice N := fun v j => reprQ (U (v,j))

theorem latticeField_continuous : Continuous (latticeField (N := N)) :=
  continuous_pi fun v => continuous_pi fun j =>
    continuous_subtypeVal.comp (continuous_apply (v,j))

theorem pin_continuous : Continuous (pin hn hm) := by
  have f (U : Config N) : field hn U = onCover hn (latticeField U) := rfl
  have e : pin hn hm = (fun A : Lattice N =>
      pinN m hm N Smoothing.profile (onCover hn A)) ∘ latticeField := by
    funext U
    exact congrArg (pinN m hm N Smoothing.profile) (f U)
  rw [e]
  exact (pinN_contDiff m hm N hn).continuous.comp (latticeField_continuous (N := N))

def pinFunction : Scalar N := ⟨fun U => pin hn hm U / x,(pin_continuous hn hm).div_const x⟩

def pinFactor : Scalar N :=
  ⟨fun U => Real.exp (-(α*δ/2) * pinFunction hn hm x U),
    (continuous_const.mul (pinFunction hn hm x).continuous).rexp⟩

def shiftedField (i : Generator N) (z : ℝ × Lattice N) : Links :=
  perturb (onCover hn z.2) (angularField hn (Pi.single i 1)) z.1

theorem shiftedField_smooth (i : Generator N) : SmoothLinks (shiftedField hn i) := by
  intro v j
  have he : ContDiff ℝ 4 (NormedSpace.exp : ℍ → ℍ) :=
    contDiff_iff_contDiffAt.mpr fun y => (NormedSpace.exp_analytic y).contDiffAt
  exact (he.comp (contDiff_fst.smul contDiff_const)).mul
    (((smooth_onCover hn) v j).comp contDiff_snd)

theorem pinFactor_reg (i : Generator N) :
    ∃ g, HasDerivAt (shiftedScalar hn i (pinFactor hn hm x δ α)) g 0 := by
  have a : ContDiff ℝ 4 (fun z => Directions.insertion δ α (physicalPin m hm N x)
      (shiftedField hn i z)) :=
    (contDiff_const.mul (((shiftedField_smooth hn i).on_pin
      (Plan.manuscript m hm N).2).div_const x)).exp
  apply scalar_reg a latticeField_continuous
  intro t U
  change Directions.insertion δ α (physicalPin m hm N x) (field hn (shift hn i t U)) = _
  rw [shift_field]
  rfl

def insertionSymbol : Symbol hn where
  f := pinFactor hn hm x δ α
  d i := Classical.choose (pinFactor_reg hn hm x δ α i)
  reg i := Classical.choose_spec (pinFactor_reg hn hm x δ α i)
  gauge g U := by
    change Real.exp (_ * (pin hn hm (transform hn g U) / x)) = _
    rw [pin_transform]
    rfl

theorem insertionSymbol_gradient (U : Config N) :
    (insertionSymbol hn hm x δ α).gradient U = α^2 * δ^2 / 4 * (pinFactor hn hm x δ α U)^2 *
      (linkDirections hn (field hn U)).gradientSq (physicalPin m hm N x) := by
  let s := insertionSymbol hn hm x δ α
  have a := (linkDirections hn (field hn U)).insertion_gradient δ α
    (regular_physicalPin m hm hn x (field hn U))
  have b : Directions.insertion δ α (physicalPin m hm N x)
      (linkDirections hn (field hn U)).point = pinFactor hn hm x δ α U := rfl
  rw [b] at a
  apply Eq.trans _ a
  simp only [Symbol.gradient,sum_apply,pow_apply,Directions.gradientSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have k := (ContinuousMap.evalCLM ℝ (M := ℝ) U).hasFDerivAt.comp_hasDerivAt 0 (s.reg i)
  have e : (ContinuousMap.evalCLM ℝ (M := ℝ) U) ∘ shiftedScalar hn i s.f =
      Directions.insertion δ α (physicalPin m hm N x) ∘
        (linkDirections hn (field hn U)).curve i := by
    funext t
    rw [Function.comp_apply,Function.comp_apply,← shift_field]
    rfl
  rw [e] at k
  exact congrArg (· ^ 2) k.deriv.symm

end KSVacuum.Physical
