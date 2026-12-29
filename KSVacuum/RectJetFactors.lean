import KSVacuum.RectJetParameters

/-!
# Bounds to any fixed order for the local inverse, rotation and log density factors
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Atlas StarBlock Mesh Metric
variable {k r : ℕ} (w : Window k) (p : Port) {C D : ℝ}

def region (w : Window k) := closedBall (1 : StarBlock.Coeff k) w.star.free
def correction (w : Window k) (p : Port) (X : StarBlock.Coeff k) :=
  reprQ (rotate (column (ports.symm p) (w.star.solve X)))
def starLog (w : Window k) (X : StarBlock.Coeff k) := Real.log (factorOn w.star X)
def singleLog (a : Color) := Real.log (freeFactor a)
def rotation (a : Color) := reprQ (rotate a)

theorem correction_smooth {X : StarBlock.Coeff k} (h : X ∈ region w) :
    ContDiffAt ℝ r (correction w p) X := by
  rw [region,mem_closedBall,dist_eq_norm] at h
  exact ((FamilyAt.rotation ((column (ports.symm p)).contDiff.contDiffAt.comp X
    (w.star.smooth X h))) : ContDiffAt ℝ ω (correction w p) X).of_le (by simp)

theorem starLog_smooth {X : StarBlock.Coeff k} (h : X ∈ region w) :
    ContDiffAt ℝ r (starLog w) X := by
  rw [region,mem_closedBall,dist_eq_norm] at h
  exact ((factorOn_smooth X w.star h).log (factorOn_pos X w.star h).ne').of_le (by simp)

theorem single_smooth {x : Color} (h : ‖x‖ < w.free) :
    ContDiffAt ℝ r singleLog x := by
  have e : freeFactor = haarJac w.free :=
    funext fun _ => (ExponentialDensity.formula _ w.box).symm
  unfold singleLog
  rw [e]
  exact (haarJac_smooth w.free r).contDiffAt.log (w.box.jac_pos h).ne'

structure Bounds (w : Window k) (r : ℕ) (C : ℝ) : Prop where
  solve : ∀ p, Uniform r (correction w p) (region w) C
  log : Uniform r (starLog w) (region w) C
  density : Uniform r singleLog (closedBall 0 (w.free/2)) C
  exp : Uniform r rotation (closedBall 0 1) C

end KSVacuum.Haar.Forest.Rect.Jets
