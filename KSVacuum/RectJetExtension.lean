import KSVacuum.RectJetLinks
import KSVacuum.RectTreeLoop

/-!
# A globally smooth parametrization agreeing with each link near its base point
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}
open Atlas
variable {U V : E → GroupQ}
open Metric

def retract (q : ℍ) : GroupQ := rotate (fun i => Atlas.component i q)

theorem retract_smooth (n : ℕ) : ContDiff ℝ n (fun q => reprQ (retract q)) := by
  have a : ContDiff ℝ n (fun q i => Atlas.component i q) :=
    contDiff_pi.mpr fun i => component_smooth i n
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  exact (rotate_smooth n _).comp q a.contDiffAt

theorem retract_out (q : ℍ) (h : q ∉ closedBall (1:ℍ) (Chart.width/2)) :
    retract q = 1 := by
  have b := le_of_not_ge (show ¬ dist q 1 ≤ Chart.width/2 from h)
  rw [dist_eq_norm] at b
  have a : (fun i => Atlas.component i q) = 0 := by
    funext i
    simp [Atlas.component,logQ_outside b]
  rw [retract,a,rotate_zero]

theorem retract_exact (g : GroupQ) (h : gap g < Chart.width/4) : retract (reprQ g) = g :=
  rotate_angle h

theorem retract_bound (n : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ Link n retract D := by
  refine eventually_constant (isCompact_closedBall (1:ℍ) (Chart.width/2)) (retract_smooth n)
    (fun x => (repr_unit _).le) ?_
  intro x h
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
  exact congrArg reprQ ((retract_out y hy).trans (retract_out x h).symm)

def chart {I : Type} (B : I → GroupQ) (X : I → ℍ) : I → GroupQ :=
  fun i => retract (X i) * B i

theorem chart_bound {I : Type} [Fintype I] (B : I → GroupQ) (i : I)
    (p : Link n retract D) :
    Link n (fun X => chart B X i) D := by
  simpa only [chart,add_zero] using (p.read i).mul (Link.const (B i))

end KSVacuum.Haar.Forest.Rect.Jets
