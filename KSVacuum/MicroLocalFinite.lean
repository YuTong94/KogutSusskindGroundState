import KSVacuum.MicroLocalRoots

/-!
# Linearity of the characteristic integrals on smooth finite sums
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

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}
variable {J : Type} [Fintype J] {u : J → Source N M}

theorem source_sum_diff (d : ∀ i, ContDiffAt ℂ ∞ (u i) x) :
    ContDiffAt ℂ ∞ (fun y => ∑ i, u i y) x :=
  ContDiffAt.sum fun i _ => d i

theorem source_sum_deriv (d : ∀ i, ContDiffAt ℂ ∞ (u i) x) (v : Input N M) :
    fderiv ℂ (fun y => ∑ i, u i y) x v = ∑ i, fderiv ℂ (u i) x v := by
  rw [fderiv_fun_sum (fun i _ => (d i).differentiableAt (by simp)),_root_.sum_apply]

variable (d : ∀ i t, ContDiffAt ℂ ∞ (u i) (track r x t))
include d

theorem initialCoeff_sum :
    initialCoeff r (fun y => ∑ i, u i y) x = ∑ i, initialCoeff r (u i) x := by
  have a : alongD r (fun y => ∑ i, u i y) x = ∑ i, alongD r (u i) x := by
    apply ContinuousMap.ext
    intro t
    rw [alongD_apply (fun a => source_sum_diff (fun i => d i a)),_root_.sum_apply,
      source_sum_deriv (fun i => d i t)]
    exact sum_congr rfl fun i _ => (alongD_apply (d i) t).symm
  rw [initialCoeff,regularized,a,_root_.map_sum,_root_.map_sum]
  rfl

theorem nextCoeff_sum (j : ℕ) :
    nextCoeff r j (fun y => ∑ i, u i y) x = ∑ i, nextCoeff r j (u i) x := by
  have a : transported r (fun y => ∑ i, u i y) x = ∑ i, transported r (u i) x := by
    apply ContinuousMap.ext
    intro t
    rw [transported_apply (fun a => source_sum_diff (fun i => d i a)),_root_.sum_apply]
    exact sum_congr rfl fun i _ => (transported_apply (d i) t).symm
  rw [nextCoeff,a,_root_.map_sum,_root_.map_sum]
  rfl

end KSVacuum.Physical.MicroEuler
