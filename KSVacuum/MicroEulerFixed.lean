import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.UnitInterval

/-!
# A contraction on a fixed ball with slack for analytic perturbations
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E : Type} [NormedAddCommGroup E] {F G : E → E} {r : ℝ}

structure Inside (F : E → E) (r : ℝ) : Prop where
  pos : 0 < r
  bound : ∀ x, ‖x‖ ≤ r → ‖F x‖ ≤ r/2
  change : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ 1/2 * ‖x-y‖

theorem Inside.lipschitz (h : Inside F r) :
    LipschitzOnWith (1/2 : ℝ≥0) F (closedBall 0 r) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [mem_closedBall,dist_zero_right] at hx hy
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  simpa using h.change x y hx hy

variable [CompleteSpace E]
theorem Inside.exists (h : Inside F r) : ∃ x, ‖x‖ ≤ r ∧ F x = x := by
  let S := closedBall (0 : E) r
  have m : Set.MapsTo F S S := by
    intro x hx
    rw [mem_closedBall,dist_zero_right] at hx ⊢
    exact (h.bound x hx).trans (half_le_self h.pos.le)
  have u : ContractingWith (1/2 : ℝ≥0) (m.restrict F S S) :=
    ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr (fun x y =>
      h.lipschitz.dist_le_mul _ x.2 _ y.2)⟩
  obtain ⟨x,hx,e,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete m u (mem_closedBall_self h.pos.le) (edist_ne_top _ _)
  exact ⟨x,by simpa only [S,mem_closedBall,dist_zero_right] using hx,e⟩

def branch (F : E → E) (r : ℝ) :=
  if h : Inside F r then Classical.choose h.exists else 0

theorem Inside.spec (h : Inside F r) : ‖branch F r‖ ≤ r ∧ F (branch F r) = branch F r := by
  rw [branch,dite_eq_left h]
  exact Classical.choose_spec h.exists

theorem Inside.interior (h : Inside F r) : ‖branch F r‖ < r :=
  (h.spec.2 ▸ h.bound _ h.spec.1 : ‖branch F r‖ ≤ r/2).trans_lt (half_lt_self h.pos)

theorem Inside.stability (h : Inside F r) {x : E} (u : ‖x‖ ≤ r) :
    ‖branch F r - x‖ ≤ 2 * ‖F x - x‖ := by
  have v := norm_sub_le_norm_sub_add_norm_sub (branch F r) (F x) x
  have t := h.change _ _ h.spec.1 u
  rw [h.spec.2] at t
  linarith only [v,t]

theorem Inside.unique (h : Inside F r) {x : E} (u : ‖x‖ ≤ r) (e : F x = x) :
    branch F r = x := by
  have t := h.stability u
  rw [e,sub_self,norm_zero,mul_zero] at t
  exact sub_eq_zero.mp (norm_le_zero_iff.mp t)

end KSVacuum.Physical.MicroEuler
