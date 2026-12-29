import KSVacuum.CoverKernelMatching
import KSVacuum.LocalJetTest
import KSVacuum.HessianChartExponential
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# One-coordinate interpolation between different finite spaces
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Compare
variable {I J X Y : Type}
    {G : Grid I} {H : Grid J} {p : J → I} {q : Y → X}
    {ρ : X → I} {σ : Y → J} {L S M R α β B C D V E : ℝ}
    {i : I} {j : J} {d : ℕ}

open Coordinates Perturbed.Variance
variable [Fintype I] [Fintype J]
    {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ}
    {x : I → ℝ} {y : J → ℝ}


def probe (x : I → ℝ) (i : I) (t : ℝ) := x + t • axis i

theorem probe_small (hx : ‖x‖ ≤ R/2) (i : I) {t : ℝ} (e : ‖t‖ ≤ R/2) :
    ‖probe x i t‖ ≤ R := by
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  exact (add_le_add hx ((mul_le_of_le_one_right (norm_nonneg _) (axis_norm i)).trans e)).trans_eq
    (add_halves _)

theorem probe_derivative {n : ℕ} (v : ∀ u, Test u n (fun _ => 1) B f)
    (x : I → ℝ) (i : I) (t : ℝ) :
    HasDerivAt (f ∘ probe x i) (grad i f (probe x i t)) t := by
  have a : HasDerivAt (probe x i) (axis i) t := by
    unfold probe
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (axis i)).const_add x
  exact ((v _).smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t a

theorem probe_smooth (v : ∀ u, Test u 2 (fun _ => 1) B f)
    (x : I → ℝ) (i : I) (t : ℝ) :
    ContDiffAt ℝ 2 (f ∘ probe x i) t := by
  refine ((v _).smooth.of_le (by simp)).comp t ?_
  exact contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)

end Compare

end KSVacuum.Hessian.Cover
