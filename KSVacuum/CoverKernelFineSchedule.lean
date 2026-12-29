import KSVacuum.CoverKernelFineCount
import KSVacuum.CoverKernelRunShrink

/-!
# Every plane no coarser than the selected input is reached by the run
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open Mesh Mesh.RunPlan
variable {N K m j i q n : ℕ} (d : Schedule N q m n j)

theorem schedule_of_grid {hm : 1 < m} {x b : ℝ} (g : Weak.GridAt m hm N x b q)
    (large : 100 ≤ m) (r : 8 < Weak.R x) (size : (m:ℝ)^2*Weak.R x^2 ≤ N)
    (f : (Plan.manuscript m hm N).2.factor q = firstPitch m N * m^j) :
    Schedule N q m (firstPitch m N) j := by
  have w := grid_shape g large r size
  exact schedule hm w.1 g.cut.mem w.2.1 f

include d

theorem Schedule.aligned (h : i ≤ j) :
    q*m^(j-i) = 32*m^(Plan.levels m N-i) := by
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (show 0 < m by have := d.large; omega) i)
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel h,mul_assoc,← pow_add,
    Nat.sub_add_cancel (h.trans d.depth.le),d.count]

theorem Schedule.label (u : K ∈ (Plan.manuscript m d.large N).2.inputs)
    (v : K ≠ N) (h : q ≤ K) :
    ∃ i ≤ j, K = q*m^(j-i) ∧ (Plan.manuscript m d.large N).2.factor K = n*m^i := by
  obtain ⟨i,hi,e,f⟩ := factor_label d.large d.room u v
  have l : i ≤ j := by
    by_contra! b
    have c := d.aligned (i := j) le_rfl
    rw [Nat.sub_self,pow_zero,mul_one] at c
    rw [e,c] at h
    exact (strict_count d.large (show Plan.levels m N-i < Plan.levels m N-j by omega)).not_ge h
  exact ⟨i,l,e.trans (d.aligned l).symm,f.trans (congrArg (fun r => r*m^i) d.pitch.symm)⟩

theorem Schedule.next (h : i < j)
    (g : KSVacuum.Grid (q*m^(j-i)) (q*m^(j-(i+1)))) (U : Links) :
    (Plan.manuscript m d.large N).2.atSize U (q*m^(j-(i+1))) =
      g.block Profile.exactRule ((Plan.manuscript m d.large N).2.atSize U (q*m^(j-i))) := by
  have t := d.depth
  have s := d.aligned h.le
  rw [show Plan.levels m N-i = Plan.levels m N-(i+1)+1 by omega] at s
  exact read_later d.large d.room g (by omega : Plan.levels m N-(i+1) < Plan.levels m N)
    s (d.aligned h) U

end KSVacuum.Haar.Forest.Rect.Slices
