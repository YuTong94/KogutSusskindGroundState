import KSVacuum.HeatIteration
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Positivity of the heat form from positive implicit steps

The ambient test functions need not satisfy the gauge constraints.
No kernel representation is assumed in taking the limit.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

namespace Problem
variable {s : ℝ} {v : Hilbert N}

variable {f g : RealSpace N}

def correlation (f g : RealSpace N) (i : ℕ) :=
  ⟪p.basisReal i,f⟫_ℝ * ⟪p.basisReal i,g⟫_ℝ

def diagonalTest (b : ℕ → ℝ) (f g : RealSpace N) := ∑' i, b i * p.correlation f g i

theorem correlation_sum (f g : RealSpace N) : Summable (fun i => |p.correlation f g i|) := by
  have h := (p.basis_orth.inner_products_summable f).add
    (p.basis_orth.inner_products_summable g)
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ h
  intro i
  simp only [correlation,abs_mul,Real.norm_eq_abs]
  nlinarith [sq_nonneg (|⟪p.basisReal i,f⟫_ℝ| - |⟪p.basisReal i,g⟫_ℝ|)]

theorem correlation_bound {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (f g : RealSpace N) (i : ℕ) :
    ‖b * p.correlation f g i‖ ≤ |p.correlation f g i| := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hb.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hb.2

theorem diagonal_value (b : ℕ → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    {a : RealSpace N} (ha : p.InState a)
    (k : ∀ i, ⟪p.basisReal i,a⟫_ℝ = b i * ⟪p.basisReal i,f⟫_ℝ) (g : RealSpace N) :
    p.diagonalTest b f g = ⟪a,g⟫_ℝ := by
  have t := (p.state_prefix ha).inner (𝕜 := ℝ) (tendsto_const_nhds (x := g))
  simp only [sum_inner,real_inner_smul_left,k,mul_assoc] at t
  have h : Summable (fun i => b i * p.correlation f g i) :=
    .of_norm_bounded (p.correlation_sum f g) (fun i => p.correlation_bound (hb i) f g i)
  exact tendsto_nhds_unique h.hasSum.tendsto_sum_nat t

def implicitWeight (t : ℝ) (n i : ℕ) := ((1 + t/(n:ℝ) * p.level i)^n)⁻¹

theorem implicit_bound (ht : 0 < t) (n i : ℕ) : p.implicitWeight t n i ∈ Set.Icc (0:ℝ) 1 := by
  have h := p.nonneg i
  exact ⟨by unfold implicitWeight; positivity,inv_le_one_of_one_le₀ (one_le_pow₀
    (le_add_of_nonneg_right (by positivity)))⟩

theorem implicit_nonneg (ht : 0 < t) (n : ℕ) (hn : 0 < n) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ p.diagonalTest (p.implicitWeight t n) f g := by
  obtain ⟨a,ha,e,k⟩ := p.resolve_power (show 0 < t/(n:ℝ) by positivity) hf n hn
  rw [p.diagonal_value _ (p.implicit_bound ht n) e k]
  exact inner_nonnegative ha hg

theorem implicit_limit (t : ℝ) (i : ℕ) :
    Tendsto (fun n => p.implicitWeight t n i) atTop (𝓝 (Real.exp (-t * p.level i))) := by
  rw [neg_mul,Real.exp_neg]
  simp only [implicitWeight,div_mul_eq_mul_div]
  exact (Real.tendsto_one_add_div_pow_exp _).inv₀ (Real.exp_pos _).ne'

theorem heat_nonneg (ht : 0 < t) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ p.diagonalTest (fun i => Real.exp (-t * p.level i)) f g := by
  have h : Tendsto (fun n => p.diagonalTest (p.implicitWeight t n) f g) atTop
      (𝓝 (p.diagonalTest (fun i => Real.exp (-t * p.level i)) f g)) :=
    tendsto_tsum_of_dominated_convergence (f := fun n i => p.implicitWeight t n i * p.correlation f g i)
      (p.correlation_sum f g) (fun i => (p.implicit_limit t i).mul_const _)
      (Eventually.of_forall fun n i => p.correlation_bound (p.implicit_bound ht n i) f g i)
  exact ge_of_tendsto h ((eventually_gt_atTop 0).mono fun n hn => p.implicit_nonneg ht n hn hf hg)

end Problem
end KSVacuum.Physical
