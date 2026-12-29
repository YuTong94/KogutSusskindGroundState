import KSVacuum.CoverKernelReflectAxes
import KSVacuum.CoverKernelReflectDyadic
import KSVacuum.CoverKernelReflectBoxLimit
import KSVacuum.RegularUpperPressureAxes

/-!
# Compatible plane transfers for every finite split and the sampled law
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : 36*(a*s) ≤ 1)
include ha hs h

theorem marked_limit {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
    {E : Set (Edge N M T → GroupQ)} (b : MeasurableSet E) :
    Tendsto (fun n : ℕ =>
      (boxMeasure (T*2^n) (magneticStep a (s/2^n) spatialPotential)).real
        (thin T (2^n) ⁻¹' E)) atTop
      (𝓝 ((boxMeasure T (kernelLimit a s spatialPotential)).real E)) := by
  refine (box_limit b ha hs h).congr (fun n => ?_)
  have w := dyadic_law (N := N) (M := M) (T := T) ha hs (by linarith only [h]) n rfl
  rw [measureReal_def,measureReal_def,← w.map_eq,Measure.map_apply w.measurable b]

theorem Z_limit (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] :
    Tendsto (fun n : ℕ => Z₀ N M (T*2^n) a (s/2^n)) atTop (𝓝 (Z N M T a s)) := by
  have f := marked_limit (N := N) (M := M) (T := T) ha hs h MeasurableSet.univ
  simpa only [Set.preimage_univ,measureReal_def,boxMeasure,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,Z₀,Z] using f

theorem plane_transfers : PlaneTransfers a s := by
  have u (n : ℕ) : a*(s/2^n) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_self (by positivity) (one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 2))).trans
      (by linarith only [h])
  exact ⟨Z_limit ha hs h,
    fun M T _ _ n => east_cycle ha (by positivity) (u n) M T,
    fun T N _ _ n => north_cycle ha (by positivity) (u n) T N,
    fun N M _ _ n => time_cycle ha (by positivity) (u n) N M⟩

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
