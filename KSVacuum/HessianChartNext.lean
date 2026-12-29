import KSVacuum.HessianChartMarked

/-!
# Differentiating one labeled entry in a new coordinate
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}
variable {r : ℕ} (G : Grid I) (j : Fin r → I)
open Real
variable {α β B C V : ℝ} {s : ℕ} {K L : (Fin r → I) → ℝ}

theorem one (i : I) : entry f x ![i] = force f x i := by
  rw [entry,iteratedFDeriv_one_apply]
  rfl

theorem pair (i b : I) : entry f x ![b,i] = matrix f x i b := by
  rw [entry,iteratedFDeriv_two_apply]
  rfl

def component (f : (I → ℝ) → ℝ) (j : Fin r → I) (x : I → ℝ) := entry f x j

def probe (j : Fin r → I) :=
  ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => I → ℝ) ℝ (fun a => axis (j a))

theorem component_derivative (h : ContDiffAt ℝ (↑(r+1 : ℕ)) f x) :
    HasFDerivAt (component f j) ((probe j).comp (fderiv ℝ (iteratedFDeriv ℝ r f) x)) x :=
  (probe j).hasFDerivAt.comp x
    (h.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self r)).hasFDerivAt

theorem component_entry (h : ContDiffAt ℝ (↑(r+1 : ℕ)) f x) (i : I) :
    fderiv ℝ (component f j) x (axis i) = entry f x (Fin.cons (α := fun _ => I) i j) := by
  rw [(component_derivative j h).fderiv,entry,iteratedFDeriv_succ_apply_left]
  change _ = fderiv ℝ (iteratedFDeriv ℝ r f) x (axis (Fin.cons (α := fun _ => I) i j 0)) _
  rw [Fin.cons_zero]
  have t : Fin.tail (fun a : Fin (r+1) => axis (Fin.cons (α := fun _ => I) i j a)) = fun b => axis (j b) := by
    funext a
    simp [Fin.tail]
  rw [t]
  rfl

theorem continuous_norm (L : (I → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i, |L (axis i)| := by
  refine L.opNorm_le_bound (by positivity) fun y => ?_
  rw [← linear_sum L y,Real.norm_eq_abs,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i)
    (abs_nonneg _)

theorem entry_norm (h : ContDiffAt ℝ (↑(r+1 : ℕ)) f x) :
    ‖fderiv ℝ (component f j) x‖ ≤ ∑ i, |entry f x (Fin.cons (α := fun _ => I) i j)| := by
  simp_rw [← component_entry j h]
  exact continuous_norm _

end KSVacuum.Hessian.Coordinates
