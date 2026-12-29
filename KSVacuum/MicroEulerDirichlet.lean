import KSVacuum.MicroEulerBoundary
import KSVacuum.MicroEulerAnalytic

/-!
# Existence and uniqueness for the short boundary problem in a uniform velocity ball
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {A B : E} {r : ℝ} {Q : C(I,E) → C(I,E) → C(I,E)} {p w : C(I,E)}

def update (A B : E) (Q : C(I,E) → C(I,E) → C(I,E)) (w : C(I,E)) :=
  velocity A B (Q (position A w) w)

def speed (A B : E) (Q : C(I,E) → C(I,E) → C(I,E)) (r : ℝ) :=
  branch (update A B Q) r

def arc (A B : E) (Q : C(I,E) → C(I,E) → C(I,E)) (r : ℝ) :=
  position A (speed A B Q r)

structure Solves (A B : E) (Q : C(I,E) → C(I,E) → C(I,E))
    (p w : C(I,E)) : Prop where
  first : p 0 = A
  last : p 1 = B
  path : Rate p w
  equation : Rate w (Q p w)

theorem Solves.fixed (h : Solves A B Q p w) : update A B Q w = w := by
  have e := h.path.recover
  rw [h.first] at e
  rw [update,← e]
  exact (h.path.boundary h.equation h.first h.last).symm

variable (u : Inside (update A B Q) r)
include u

theorem selected_norm : ‖speed A B Q r‖ < r := u.interior

theorem selected_solves : Solves A B Q (arc A B Q r) (speed A B Q r) := by
  have v : velocity A B (Q (arc A B Q r) (speed A B Q r)) = speed A B Q r := u.spec.2
  refine ⟨start _ _,?_,position_rate A _,?_⟩
  · unfold arc
    rw [← v]
    exact finish ..
  exact (congrArg (fun z => Rate z (Q (arc A B Q r) (speed A B Q r))) v).mp (velocity_rate A B _)

theorem selected_unique (s : Solves A B Q p w) (b : ‖w‖ ≤ r) :
    p = arc A B Q r ∧ w = speed A B Q r := by
  have e : speed A B Q r = w := u.unique b s.fixed
  refine ⟨?_,e.symm⟩
  exact s.path.recover.trans (by rw [arc,s.first,e])

end KSVacuum.Physical.MicroEuler
