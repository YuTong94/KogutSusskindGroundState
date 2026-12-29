import KSVacuum.RootedJetTiling
import KSVacuum.RootedJetProbe
import KSVacuum.VarianceSymmetryCopy

/-!
# Distant images of an impulse across a nested pair of boxes
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Hessian.Coordinates
open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T N' M' T' n m l n' m' l' k : ℕ}
  {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}
  [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T']
  [NeZero n] [NeZero m] [NeZero l] [NeZero n'] [NeZero m'] [NeZero l']
  {L : (Edge n m l → Color) →ₗ[ℝ] (Edge N M T → ℍ)}
  {L' : (Edge n' m' l' → Color) →ₗ[ℝ] (Edge N' M' T' → ℍ)}
  (h : ParentTiling N M T N' M' T') (u : ParentTiling n m l n' m' l')
variable {R S : ℕ} (v x : Energy.Lattice) (i a : Series.Slot)
  (fit : FitsWindow n m l R) (r : R ≤ S) (t : slotDistance v a ≤ R)
  {μ : ℝ} (p : 0 ≤ μ)

include fit t r

omit [NeZero n] [NeZero m] [NeZero l] in
theorem ParentTiling.local_direction :
    u.localAngles v R (boxDirection n m l R v a) = boxDirection n' m' l' S v a :=
  u.local_pick v fit a.1 t _ le_rfl r

include p in
theorem ParentTiling.direction_error :
    Growing (project n' m' l' v) (8*μ) (exp (-μ*R) * exp μ)
      (u.angles (boxDirection n m l R v a) - boxDirection n' m' l' S v a) := by
  intro e d he
  rw [← u.local_direction v a fit r t,Pi.sub_apply,u.localAngles_apply,u.angles_apply]
  split
  · rw [sub_self,norm_zero]
    positivity
  rename_i b
  have h : R < d := lt_of_not_ge fun h => b (he.mono h)
  rw [sub_zero,← exp_add,← exp_add]
  have z : ‖boxDirection n m l R v a‖ ≤ 1 := (insert_bound _ _).trans (axis_norm _)
  apply ((norm_le_pi_norm _ _).trans z).trans
  apply one_le_exp_iff.mpr
  linarith only [p,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le : (R:ℝ) ≤ d) p]

end KSVacuum.Haar.Forest.Rect.Mesh
