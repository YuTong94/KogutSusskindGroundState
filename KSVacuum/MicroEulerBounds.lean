import KSVacuum.MicroEulerDirichlet

/-!
# Quantitative sufficient bounds for short-time paths and stability under a force perturbation
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {A B : E} {r : ℝ} {Q : C(I,E) → C(I,E) → C(I,E)} {p w : C(I,E)}

def Admissible (A : E) (Q : C(I,E) → C(I,E) → C(I,E)) (r : ℝ) : Prop :=
  (∀ w, ‖w‖ ≤ r → ‖Q (position A w) w‖ ≤ r/8) ∧
  ∀ w z, ‖w‖ ≤ r → ‖z‖ ≤ r → ‖Q (position A w) w - Q (position A z) z‖ ≤ 1/4 * ‖w-z‖

theorem Admissible.inside (q : Admissible A Q r) (u : 0 < r) (h : ‖B-A‖ ≤ r/4) :
    Inside (update A B Q) r := by
  refine ⟨u,fun w b => ?_,fun w z b c => ?_⟩
  · exact (velocity_norm A B _).trans (by linarith only [q.1 w b,h])
  exact (velocity_sub A B _ _).trans (by linarith only [q.2 w z b c])

theorem speed_stability {F : C(I,E) → C(I,E) → C(I,E)} {L : ℝ}
    (u : Inside (update A B Q) r) (h : Solves A B F p w) (b : ‖w‖ ≤ r)
    (e : ‖Q p w - F p w‖ ≤ L) :
    ‖speed A B Q r - w‖ ≤ 4*L := by
  have t := u.stability b
  have j := h.path.recover
  rw [h.first] at j
  have a : ‖update A B Q w - w‖ ≤ 2*L := by
    conv_lhs => arg 1; rhs; rw [← h.fixed]
    rw [update,update,← j]
    exact (velocity_sub A B _ _).trans (mul_le_mul_of_nonneg_left e zero_le_two)
  exact t.trans (by linarith only [a])

theorem arc_stability {F : C(I,E) → C(I,E) → C(I,E)} {L : ℝ}
    (u : Inside (update A B Q) r) (h : Solves A B F p w) (b : ‖w‖ ≤ r)
    (e : ‖Q p w - F p w‖ ≤ L) (t : I) :
    ‖arc A B Q r t - p t‖ ≤ 8*L * (t:ℝ) * (1-t) := by
  have a := selected_solves u
  refine (a.path.compare h.path (a.first.trans h.first.symm) (a.last.trans h.last.symm) t).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr t.2.2)
  apply mul_le_mul_of_nonneg_right _ t.2.1
  linarith only [speed_stability u h b e]

end KSVacuum.Physical.MicroEuler
