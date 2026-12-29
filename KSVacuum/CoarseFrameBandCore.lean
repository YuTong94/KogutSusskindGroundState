import KSVacuum.CoarseFrameBandField

/-!
# Continuous extension of the bounded scalar chart for measurable local readouts
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

open Atlas
variable {k n m l r R N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh k N M T n m l) (w : Window k)
open Metric

def clamp (x : P.Scalar → ℝ) (j : P.Scalar) := max (-w.core) (min w.core (x j))

theorem clamp_cont : Continuous (clamp P w) :=
  continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

theorem clamp_bound (x : P.Scalar → ℝ) : ‖clamp P w x‖ ≤ w.core := by
  refine (pi_norm_le_iff_of_nonneg w.core_pos.le).mpr fun i => ?_
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (neg_le_self w.core_pos.le) (min_le_left _ _)⟩

theorem clamp_at {x y : P.Scalar → ℝ} (h : ‖x‖ ≤ w.core)
    {i : P.Scalar} (e : y i = x i) : clamp P w y i = x i := by
  have a := (norm_le_pi_norm x i).trans h
  rw [Real.norm_eq_abs,abs_le] at a
  rw [clamp,e,min_eq_right a.2,max_eq_right a.1]

theorem field_cont {E : Type} [TopologicalSpace E]
    {B : Edge n m l → GroupQ} (a : Curvature B w.parent)
    {x : E → P.Scalar → ℝ} {H : E → P.Internal → GroupQ}
    (b : Continuous x) (c : Continuous H) :
    Continuous (fun z => field P w B (clamp P w (x z),H z)) := by
  refine P.fiber_param w (V := fun _ : E => B) (y := fun z => P.bundle (clamp P w (x z)))
    (H := H) continuous_const (P.bundle.continuous.comp ((clamp_cont P w).comp b)) (fun _ => a)
    (fun z => P.bundle_cube w w.core_lt ?_) c
  exact mem_closedBall_zero_iff.mpr (clamp_bound P w (x z))

def localField (B : Edge n m l → GroupQ) (z : (P.Scalar → ℝ) × (P.Internal → GroupQ)) :=
  field P w B (clamp P w z.1,z.2)

theorem localField_cont {B : Edge n m l → GroupQ} (a : Curvature B w.parent) :
    Continuous (localField P w B) :=
  field_cont P w a continuous_fst continuous_snd

theorem localField_eq (B : Edge n m l → GroupQ)
    (z : (P.Scalar → ℝ) × (P.Internal → GroupQ)) (h : ‖z.1‖ ≤ w.core) :
    localField P w B z = field P w B z := by
  have t : clamp P w z.1 = z.1 := funext fun _ => clamp_at P w h rfl
  rw [localField,t]

end KSVacuum.Haar.Forest.Rect.Mesh.Band
