import KSVacuum.VarianceSymmetryHistoryMass
import KSVacuum.VarianceSymmetryHistoryPath
import KSVacuum.VarianceSymmetryHistoryLog

/-!
# The additive correction on complete histories
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

namespace GridMove
variable {h : GridMove U V} (r : h.HistoryStep α A ρ z G F S W)
  {φ : U.Links → ℝ≥0∞} {ψ : V.Links → ℝ≥0∞}
  {x : U.Links} {y : V.Links}

open Set
attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian
attribute [local irreducible] cubeRadius freeRadius chargeWidth gridJetRate rootJetBudget

def cubeLog (h : GridMove U V) (α A ρ z : ℝ) (G : Entries) :=
  (V.good ρ (h.k*z)).indicator (fun y => log (h.fullMass α A z G y))

theorem cubeLog_of_mem (a : y ∈ V.good ρ (h.k*z)) :
    h.cubeLog α A ρ z G y = log (h.fullMass α A z G y) :=
  indicator_of_mem a _

include r in
theorem HistoryStep.cubeLog_measurable : Measurable (h.cubeLog α A ρ z G) := by
  let D := V.good ρ (h.k*z)
  have d : MeasurableSet D := (V.good_closed _ _).measurableSet
  refine measurable_of_restrict_of_restrict_compl d ?_ ?_
  · have e : D.domRestrict (h.cubeLog α A ρ z G) =
        fun y => log (h.fullMass α A z G y.val) :=
      funext fun y => cubeLog_of_mem y.property
    rw [e]
    exact r.fullMass_measurable.log
  have e : Dᶜ.domRestrict (h.cubeLog α A ρ z G) = fun _ => 0 :=
    funext fun y => indicator_of_notMem y.property (fun v => log (h.fullMass α A z G v))
  rw [e]
  exact measurable_const

end GridMove

namespace GridRun
open Set
variable {t : GridRun X Y c B β n} {i : ℕ} {R : ℝ}
  {scale scalar price : ℕ → ℝ} {G : ℕ → Entries}
  (s : t.HistorySteps α A ρ scale G scalar price)

variable (t) (α A ρ) (scale) (G)

/-- Sum of the logarithms of the reciprocals of the normalized child factors
after cancellation of the chart Jacobians. -/
def adjustment : ∀ i, i ≤ n → t.Path → ℝ
  | 0, _, _ => 0
  | i+1, hi, p => ((t.level i).energy (G i) (scale i) (p i) +
      (t.move i hi).cubeLog α A ρ (scale i) (G i) (p (i+1))) +
      adjustment i (Nat.le_of_succ_le hi) p

variable {t α A ρ scale G}

include s in
theorem HistorySteps.adjustment_measurable (hi : i ≤ n) :
    Measurable (t.adjustment α A ρ scale G i hi) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    exact ((((t.level i).energy_measurable (G i) (scale i)).comp (measurable_pi_apply i)).add
      ((s.step i hi).cubeLog_measurable.comp (measurable_pi_apply (i+1)))).add
        (ih (Nat.le_of_succ_le hi))

theorem adjustment_later (hi : i ≤ n) (p : t.Path) {j : ℕ} (hj : i < j)
    (y : (t.level j).Links) :
    t.adjustment α A ρ scale G i hi (t.write j (y,p)) = t.adjustment α A ρ scale G i hi p := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := ih (Nat.le_of_succ_le hi) (Nat.lt_of_succ_lt hj)
    rw [adjustment,adjustment,e,write,Function.update_of_ne hj.ne,
      Function.update_of_ne (Nat.lt_of_succ_lt hj).ne]

theorem adjustment_write (hi : i < n) (p : t.Path) {y : (t.level (i+1)).Links}
    (a : y ∈ (t.level (i+1)).good ρ ((t.move i hi).k * scale i)) :
    t.adjustment α A ρ scale G (i+1) hi (t.write (i+1) (y,p)) =
      ((t.level i).energy (G i) (scale i) (p i) +
        log ((t.move i hi).fullMass α A (scale i) (G i) y)) +
      t.adjustment α A ρ scale G i hi.le p := by
  rw [adjustment,adjustment_later hi.le p (Nat.lt_succ_self i),write,Function.update_self,
    Function.update_of_ne (Nat.lt_succ_self i).ne,GridMove.cubeLog_of_mem a]

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
