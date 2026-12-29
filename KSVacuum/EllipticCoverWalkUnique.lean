import KSVacuum.EllipticCoverWalkWeights

/-!
# Uniqueness of the bounded massive solution from its walk expansion
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

namespace Walk
variable {a c H : ℝ} {x y : ℤ} {U V : PlaneC}

def tail (k : ℕ) (a : ℝ) (U : PlaneC) (x y : ℤ) (n : ℕ) :=
  (ratio k a : ℂ)^n * iter n U x y

theorem tail_zero (u : Bounded U H) (k : ℕ) (ha : 0 < a) (x y : ℤ) :
    Tendsto (tail k a U x y) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg k a) (ratio_lt k ha)).mul_const H
  rw [zero_mul] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [tail,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ratio_nonneg k a)]
  exact mul_le_mul_of_nonneg_left (bounded u n x y) (pow_nonneg (ratio_nonneg k a) _)

def Equation (k : ℕ) (a : ℝ) (V U : PlaneC) :=
  U = fun x y => ((denom k a:ℂ)⁻¹ * V x y) + (ratio k a:ℂ) * step U x y

theorem telescope (h : Equation k a V U) (x y : ℤ) (n : ℕ) :
    term k a V x y n = tail k a U x y n - tail k a U x y (n+1) := by
  have u : iter n U = fun x y => (denom k a:ℂ)⁻¹ * iter n V x y +
      (ratio k a:ℂ) * iter (n+1) U x y := by
    have z := congrArg (iter n) (show U = _ from h)
    rw [affine,apply_step] at z
    exact z
  rw [tail,tail,u,term,weight,pow_succ]
  push_cast
  ring

theorem unique {K : ℝ} (ha : 0 < a) (h : Equation k a V U)
    (v : Bounded V H) (u : Bounded U K) : resolvent k a V = U := by
  funext x y
  apply HasSum.tsum_eq
  rw [hasSum_iff_tendsto_nat_of_summable_norm (absolute v k ha x y)]
  simp_rw [telescope h,sum_range_sub']
  have e := tendsto_const_nhds (x := U x y) (f := atTop (α := ℕ))
  have b := e.sub (tail_zero u k ha x y)
  rw [sub_zero] at b
  simpa only [tail,pow_zero,one_mul,iter] using b

end Walk

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
