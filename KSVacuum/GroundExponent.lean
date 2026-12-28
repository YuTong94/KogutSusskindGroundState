import KSVacuum.NormalDensity

/-!
# Identification of the square-root density with the pinned oscillator

The change of variables B₀ is generally not orthogonal. The exponent
must use its inverse before resolving the normal modes.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal InnerProductSpace
namespace KSVacuum.Initialization

variable {ι : Type} [Fintype ι]

open Real
variable [DecidableEq ι] {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
  {l u : ℝ} (h : Range T l u)

open Oscillator LinearMap

theorem Range.square (x : EuclideanSpace ℝ ι) : h.factor (h.factor x) = T x := by
  apply ext_inner_left ℝ
  intro z
  have r : IsSelfAdjoint (squareRoot T) := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
      exact (CFC.sqrt_nonneg _).isSelfAdjoint.map _
  change ⟪z,squareRoot T (squareRoot T x)⟫_ℝ = _
  rw [← ContinuousLinearMap.adjoint_inner_left,r.adjoint_eq,h.sqrt_pair]

include h in
theorem Range.surj : Function.Surjective T := by
  intro x
  exact ⟨h.factor.symm (h.factor.symm x),by rw [← h.square,h.factor.apply_symm_apply,
    h.factor.apply_symm_apply]⟩

variable {N m M : ℕ} (hn : 0 < N) (hm : 1 < m) (r : Plan N M)
  {x : ℝ}

def groundForm (A : Space N) :=
  ∑ i, freq hn r 1 i * ⟪basis hn r 1 i,A⟫_ℝ ^ 2

theorem ground_pair (A : Space N) (a : ℝ) :
    groundForm hn r (a • inverseRoot hn r A) = a^2 * ⟪A,inverseRoot hn r A⟫_ℝ := by
  rw [groundForm,root_pair,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have p : 0 < freq hn r 1 i := lt_of_lt_of_le (by norm_num)
    (positive_floor hn r (by norm_num) le_rfl i)
  have e : ⟪basis hn r 1 i,a • inverseRoot hn r A⟫_ℝ = a * (freq hn r 1 i)⁻¹ * ⟪basis hn r 1 i,A⟫_ℝ := by
    refine (real_inner_smul_right (basis hn r 1 i) (inverseRoot hn r A) a).trans ?_
    rw [← root_symm hn r,inverse_mode,mul_assoc]
    exact congrArg (a*·) (real_inner_smul_left (basis hn r 1 i) A (freq hn r 1 i)⁻¹)
  rw [e]
  field_simp

theorem ground_covariance (z : Residual N) :
    groundForm hn (Plan.manuscript m hm N).2 ((coordinates hn).symm (covariance hn hm x z)) =
      x/2 * ⟪z,covariance hn hm x z⟫_ℝ := by
  rw [covariance_pair]
  change groundForm _ _ ((coordinates hn).symm ((x/2) • coordinates hn
    (inverseRoot hn (Plan.manuscript m hm N).2 (adjoint (B₀ hn) z)))) = _
  rw [map_smul,(coordinates hn).symm_apply_apply,ground_pair,pow_two,mul_assoc]

theorem ground_exponent (k : Range (covariance hn hm x) l u) (z : Residual N) :
    groundForm hn (Plan.manuscript m hm N).2 ((coordinates hn).symm z) =
      x/2 * ‖k.factor.symm z‖^2 := by
  obtain ⟨y,rfl⟩ := k.surj z
  rw [ground_covariance,← k.square,k.factor.symm_apply_apply,← real_inner_self_eq_norm_sq,k.square]
  exact congrArg (fun a : ℝ => x/2*a) (k.sqrt_pair y y).symm

theorem ground_wave (hx : 0 < x) (k : Range (covariance hn hm x) l u) (z : Residual N) :
    k.amplitude z = k.amplitude 0 *
      exp (-groundForm hn (Plan.manuscript m hm N).2 ((coordinates hn).symm z) / (2*x)) := by
  rw [Range.amplitude,Range.amplitude,map_zero,norm_zero,ground_exponent hn hm k]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,zero_div,exp_zero,mul_one]
  congr 2
  field_simp
  ring

end KSVacuum.Initialization
