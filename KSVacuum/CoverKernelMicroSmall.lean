import KSVacuum.CoverKernelMicroWindow

/-!
# Common smallness range for the barrier and the Taylor expansion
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
open Barrier

theorem weak_small {P : ℝ → Prop} (e : ∀ᶠ a in 𝓝[>] (0:ℝ), P a) : Weak.small P := by
  obtain ⟨y,h,g⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp e
  exact ⟨min (1/2) y,lt_min (by norm_num) h,(min_le_left ..).trans_lt (by norm_num),
    fun _ p q => g ⟨p,q.trans (min_le_right ..)⟩⟩

variable {r c R δ η₀ ρ S C W : ℝ}

structure Microscopic (r c R δ η₀ ρ W C a : ℝ) : Prop where
  window : SourceWindow R δ η₀ ρ a
  bound : 36*(a*c) ≤ 1
  relative : Relative r c a W (errorPrice C)
  inside : threshold ρ a ≤ W/64
  offset : 1 ≤ log (2/a)

theorem microscopic (p : 0 < R) (q : 0 < δ) (g : 0 < η₀) (b : 0 < ρ)
    (w : MicroEuler.Slab r S c) (t : TimeWindow c W S physicalDrift)
    (h : 0 ≤ C) (u : UniformCoefficients r c S C) :
    Weak.small (Microscopic r c R δ η₀ ρ W C) := by
  have e := weak_small (relative_eventually w t h u)
  have d := power_small zero_lt_one (36*c) zero_lt_one
  have k := child_small ρ (div_pos t.radius (by norm_num : (0:ℝ) < 64))
  apply ((source_window p q g b).and (d.and (e.and (k.and (Weak.log_large 0))))).mono
  rintro a pa _ ⟨s,f,m,n,l⟩
  rw [rpow_one] at f
  refine ⟨s,by rw [mul_comm a, ← mul_assoc]; exact f,m,n,?_⟩
  exact ((le_max_left ..).trans l).trans
    (log_le_log (one_div_pos.mpr pa) (div_le_div_of_nonneg_right one_le_two pa.le))

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
