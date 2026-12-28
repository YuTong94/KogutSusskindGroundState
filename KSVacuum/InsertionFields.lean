import KSVacuum.PinSymbol

/-!
# Multipliers for the partition function and for the marked insertion
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector}
open Scalar


variable (hn : 0 < N) (hm : 1 < m) (x δ α : ℝ)

def factor : Scalar N :=
  ⟨fun U => Real.exp (-(α*δ) * pinFunction hn hm x U),
    (continuous_const.mul (pinFunction hn hm x).continuous).rexp⟩

theorem factor_square :
    (insertionSymbol hn hm x δ α).f ^ 2 = factor hn hm x δ α := by
  ext U
  rw [pow_apply]
  change (Real.exp _ ) ^ 2 = Real.exp _
  rw [sq,← Real.exp_add]
  congr 1
  ring

theorem factor_half :
    (insertionSymbol hn hm x δ α).f = factor hn hm x (δ/2) α := by
  ext U
  change Real.exp _ = Real.exp _
  congr 1
  ring

theorem factor_range {x δ α : ℝ} (hx : 0 < x) (hd : 0 < δ) (ha : 0 ≤ α) (U : Config N) :
    (insertionSymbol hn hm x δ α).f U ∈ Set.Icc (Real.exp (-(α*δ/2)*(16/x))) 1 := by
  have e := physicalPin_bounds (N := N) m hm hx (unitary hn U).ball
  change Real.exp (-(α*δ/2) * physicalPin m hm N x (field hn U)) ∈ _
  rw [Set.mem_Icc,Real.exp_le_exp,Real.exp_le_one_iff]
  exact ⟨mul_le_mul_of_nonpos_left e.2 (by exact neg_nonpos.mpr (by positivity)),
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) e.1⟩

theorem pinFunction_reg (i : Generator N) :
    ∃ g, HasDerivAt (shiftedScalar hn i (pinFunction hn hm x)) g 0 := by
  have a : ContDiff ℝ 4 (fun z => physicalPin m hm N x (shiftedField hn i z)) :=
    ((shiftedField_smooth hn i).on_pin (Plan.manuscript m hm N).2).div_const x
  apply scalar_reg a latticeField_continuous
  intro t U
  change physicalPin m hm N x (field hn (shift hn i t U)) = _
  rw [shift_field]
  rfl

def pinSymbol : Symbol hn where
  f := pinFunction hn hm x
  d i := Classical.choose (pinFunction_reg hn hm x i)
  reg i := Classical.choose_spec (pinFunction_reg hn hm x i)
  gauge g U := by
    change pin hn hm (transform hn g U) / x = _
    rw [pin_transform]
    rfl

def force : Scalar N := x • (pinSymbol hn hm x).gradient

theorem force_value (U : Config N) :
    force hn hm x U = x * (linkDirections hn (field hn U)).gradientSq (physicalPin m hm N x) := by
  let s := pinSymbol hn hm x
  simp only [force,smul_apply,smul_eq_mul,Symbol.gradient,sum_apply,pow_apply,Directions.gradientSq]
  apply congrArg (x * ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  have k := (ContinuousMap.evalCLM ℝ (M := ℝ) U).hasFDerivAt.comp_hasDerivAt 0 (s.reg i)
  have e : (ContinuousMap.evalCLM ℝ (M := ℝ) U) ∘ shiftedScalar hn i s.f =
      physicalPin m hm N x ∘ (linkDirections hn (field hn U)).curve i := by
    funext t
    rw [Function.comp_apply,Function.comp_apply,← shift_field]
    rfl
  rw [e] at k
  exact congrArg (· ^ 2) k.deriv.symm

theorem factor_gradient :
    (-(x/2)) • (insertionSymbol hn hm x δ α).gradient =
    (-(α^2*δ^2/8)) • (factor hn hm x δ α * force hn hm x) := by
  ext U
  rw [smul_apply,smul_apply,mul_apply,smul_eq_mul,smul_eq_mul,insertionSymbol_gradient,
    force_value,← factor_square,pow_apply]
  change -(x/2) * _ = -(α^2*δ^2/8) * ((pinFactor hn hm x δ α U)^2 * _)
  ring

end KSVacuum.Physical
