import KSVacuum.CoverKernelMicroTaylor
import KSVacuum.VarianceSymmetryCost
import KSVacuum.VarianceSymmetryReady

/-!
# A microscopic Taylor window uniform in the rectangular periods
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped ContDiff Classical Quaternion ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Physical.PW.Micro

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms Perturbed.Variance.Roots
open Exhaustion hiding origin

structure SourceWindow (R δ η₀ ρ a : ℝ) : Prop where
  positive : 0 < a
  small : a ≤ 1
  scale : windowAngle 1 η₀ ρ (2*Rect.logCost) 1 a ≤ a^((46:ℝ)/100)
  room : windowAngle 1 η₀ ρ (2*Rect.logCost) 1 a < R
  allowed : threshold ρ a ≤ δ
  clipped : 2*(treeDepth η₀ a:ℝ)*threshold ρ a ≤ min (δ/4) (Chart.width/8)

theorem source_window {R δ η₀ ρ : ℝ} (p : 0 < R) (q : 0 < δ) (g : 0 < η₀) (b : 0 < ρ) :
    Weak.small (SourceWindow R δ η₀ ρ) := by
  have e := windowAngle_small g b (mul_nonneg zero_le_two logCost_pos.le) 1 1
  have s := power_small (by norm_num : (0:ℝ) < 46/100) 1 (half_pos p)
  have d := box_small 1 g b
    (lt_min (show 0 < δ/4 by positivity) (div_pos Chart.width_pos (by norm_num : (0:ℝ) < 8)))
  apply (e.and (s.and ((child_small ρ q).and d))).mono
  rintro a ha u ⟨w,h,l,t⟩
  rw [one_mul] at h
  refine ⟨ha,u.le,w,w.trans_lt (h.trans_lt (half_lt_self p)),l,?_⟩
  simpa only [treeDepth,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,one_mul] using t

variable {N M T N' M' T' j d L : ℕ} [NeZero N] [NeZero M] [NeZero T]
  [NeZero N'] [NeZero M'] [NeZero T']
  {r c R δ μ E ν D : ℝ} {K : ℕ → ℕ → ℝ}

namespace RootBounds
variable (h : RootBounds r c R δ μ E ν D K)
include h

variable {η₀ ρ a : ℝ} (V : Edge N M T → GroupQ) (x : Vert N M T)
  (s : SourceWindow R δ η₀ ρ a) (fit : FitsWindow N M T (treeDepth η₀ a))
  (v : Curvature V (threshold ρ a))

include s fit v in
theorem truncate (m : η₀ ≤ μ) (hj : j ≤ 4) :
    |rootOrder r c V j x - chart N M T r c j (root x)
      (boxAngles N M T (root x) (treeDepth η₀ a) V)| ≤ E * exp (-η₀ * logBox η₀ a) := by
  have k : 2*(treeDepth η₀ a:ℝ)*threshold ρ a < Chart.width/4 := by
    linarith only [Chart.width_pos,s.clipped.trans (min_le_right ..)]
  have b := boxAngles_recovers (root x) V fit v k
  rw [root_projects] at b
  have g := v.mono s.allowed
  rw [h.gauge j hj V (align V x) x g,chart,b,root_projects,neg_mul]
  apply exterior_rate (F := fun W => rootOrder r c W j) (h.exterior j hj) le_rfl m le_rfl
    h.size x _ _ _ ((curvature_frame _).mpr g) _ (windowLinks_agree V x (by unfold treeDepth; omega))
  apply (windowLinks_curvature V x fit v).mono
  linarith only [s.clipped.trans (min_le_left ..)]

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
