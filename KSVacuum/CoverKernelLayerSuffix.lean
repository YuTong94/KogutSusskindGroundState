import KSVacuum.CoverKernelFineEnds
import KSVacuum.Derivative

/-!
# The exact pin plan at every retained scale
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical Quaternion
namespace KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun

open Physical Mesh RunPlan TreeChart
open Uneven.Slab.Elliptic Uneven.Slab

variable {N l m n j i M L K : ℕ} {hm : 1 < m} {x : ℝ}
  {g : Weak.Split m hm N x} (a : ScheduledRun g l n j)

def withInput (e : L = K) (r : Plan K M) : Plan L M := e.symm ▸ r

theorem withInput_reduce (e : L = K) (r : Plan K M) (U : Links) :
    (withInput e r).reduce Profile.exactRule U = r.reduce Profile.exactRule U := by
  subst L
  rfl

theorem withInput_B (e : L = K) (r : Plan K M) (A : Links) :
    Linear.B (withInput e r) A = Linear.B r A := by
  subst L
  rfl

include a in
theorem parentGrid (i : ℕ) : KSVacuum.Grid (g.L*m^(i+1)) (g.L*m^i) :=
  ⟨a.plan.spatial_pos _,by rw [pow_succ,← mul_assoc]; exact Nat.le_mul_of_pos_right _ a.plan.m_pos⟩

/-- The pin left after eliminating the narrower spatial scales. -/
def suffix : (i : ℕ) → Plan (g.L*m^i) (Plan.manuscript m hm N).1
  | 0 => withInput (by simp) g.coarse
  | i+1 => .step (a.parentGrid i) (suffix i)

def firstSuffix : Plan N (Plan.manuscript m hm N).1 :=
  .step a.plan.initial (a.suffix j)

theorem suffix_zero (A : Links) :
    Linear.B (a.suffix 0) A = Linear.B g.coarse A := by
  rw [suffix,withInput_B]

theorem suffix_step (i : ℕ) (A : Links) :
    Linear.B (a.suffix (i+1)) A = Linear.B (a.suffix i) (Linear.block (a.parentGrid i) A) := by
  rw [suffix]
  rfl

theorem adjacent (h : i < j) (U : Links) :
    (Plan.manuscript m hm N).2.atSize U (g.L*m^i) =
      (a.parentGrid i).block Profile.exactRule
        ((Plan.manuscript m hm N).2.atSize U (g.L*m^(i+1))) := by
  have r := a.shape.next (show j-(i+1) < j by omega)
  rw [show j-(j-(i+1)) = i+1 by omega,show j-(j-(i+1)+1) = i by omega] at r
  exact r (a.parentGrid _) U

theorem suffix_reduce (h : i ≤ j) (U : Links) :
    (a.suffix i).reduce Profile.exactRule ((Plan.manuscript m hm N).2.atSize U (g.L*m^i)) =
      g.coarse.reduce Profile.exactRule ((Plan.manuscript m hm N).2.atSize U g.L) := by
  induction i with
  | zero => rw [suffix,withInput_reduce,pow_zero,mul_one]
  | succ i ih =>
    rw [suffix,Plan.reduce,← a.adjacent h]
    exact ih (by omega)

theorem firstSuffix_reduce (U : Links) :
    a.firstSuffix.reduce Profile.exactRule U =
      (Plan.manuscript m hm N).2.reduce Profile.exactRule U := by
  rw [firstSuffix,Plan.reduce,← read_first hm a.shape.room a.plan.initial a.shape.count,
    a.suffix_reduce le_rfl,g.factors.field,← g.factors.output]

end KSVacuum.Haar.Forest.Rect.Slices.ScheduledRun
