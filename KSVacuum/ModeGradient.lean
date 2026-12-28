import KSVacuum.GroundScore

/-!
# Transporting gradient energy through the actual covariance square root

Each complex derivative is treated as two real continuous linear
functionals. The only frequency estimate used is ω ≥ 9/10.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
open scoped InnerProductSpace
namespace KSVacuum.Well
open Initialization Oscillator

variable {N m : ℕ} (hn : 0 < N) (hm : 1 < m) {x l u : ℝ} {f : Residual N → ℂ}

local notation "R₀" => Sigma.snd (Plan.manuscript m hm N)
local notation "β₀" => basis hn R₀ 1
local notation "ω₀" => freq hn R₀ 1

variable (r : Range (covariance hn hm x) l u)

variable {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (Residual N))

theorem directional_parseval (L : StrongDual ℝ (Residual N)) :
    (∑ i, L (r.factor (b i)) ^ 2) =
      x/2 * ∑ j, (ω₀ j)⁻¹ * L (line hn hm j) ^ 2 := by
  let z := (InnerProductSpace.toDual ℝ (Residual N)).symm L
  have e (a : Residual N) : L a = ⟪z,a⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
  have d (i : ι) : L (r.factor (b i)) = ⟪r.factor z,b i⟫_ℝ :=
    (e _).trans (factor_symm hn hm r _ _).symm
  simp_rw [d]
  rw [b.sum_sq_inner_left,← real_inner_self_eq_norm_sq]
  change ⟪squareRoot _ z,squareRoot _ z⟫_ℝ = _
  rw [r.sqrt_pair,covariance_pair,root_pair]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [LinearMap.adjoint_inner_right,← sq,e,line,real_inner_comm z]

theorem directional_bound (hx : 0 < x) (L : StrongDual ℝ (Residual N)) :
    9/10 * (∑ i, L (r.factor (b i)) ^ 2) ≤
      x/2 * ∑ j, L (line hn hm j) ^ 2 := by
  rw [directional_parseval hn hm r b L,mul_left_comm,mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (half_pos hx).le
  have w := omega_min hn hm j
  have p : 0 < ω₀ j := by linarith
  rw [← mul_assoc,← div_eq_mul_inv]
  exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one p).mpr w)

theorem complex_bound (hx : 0 < x) (L : Residual N →L[ℝ] ℂ) :
    9/10 * (∑ i, ‖L (r.factor (b i))‖^2) ≤
      x/2 * ∑ j, ‖L (line hn hm j)‖^2 := by
  let A := Complex.reCLM.comp L
  let B := Complex.imCLM.comp L
  have e (y : Residual N) : ‖L y‖^2 = (A y)^2 + (B y)^2 :=
    sub_eq_iff_eq_add'.mp (Complex.sq_norm_sub_sq_re _)
  simp only [e,sum_add_distrib,mul_add]
  exact add_le_add (directional_bound hn hm r b hx A) (directional_bound hn hm r b hx B)

end KSVacuum.Well
