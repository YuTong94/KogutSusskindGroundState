import KSVacuum.GaugePoincare
import KSVacuum.HorizontalPenalty

/-!
# Section 7.4 — the unrestricted gap

An exact form-domain bound for all vectors orthogonal to the gauge
invariants yields a comparison of the full and physical spectral gaps.
The proof also works at positive pin strength.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Physical

variable {N m : ℕ} (hn : 0 < N) (hN : 2 ≤ N) (hm : 1 < m)
  {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u)

include hN hx hu

theorem unrestricted_first :
    Variational.first (form hn hm .full x u) = Variational.first (form hn hm .physical x u) :=
  (Variational.levels (fullProblem hN hm hx hu).diagonal.discrete).1.trans
    ((same_bottom hN hm hx hu).symm.trans
      (Variational.levels (physicalProblem hN hm hx hu).diagonal.discrete).1.symm)

theorem charged_sector (v : States hn .full) (h : v.val ∈ (invariant hn)ᗮ) :
    3*x/64 * ‖v‖^2 ≤ form hn hm .full x u v -
      Variational.first (form hn hm .full x u) * ‖v‖^2 := by
  have e : Variational.first (form hn hm .full x u) =
      (fullProblem hN hm hx hu).level 0 :=
    (Variational.levels (fullProblem hN hm hx hu).diagonal.discrete).1
  rw [e]
  apply le_trans _ (vertex_penalty hN hm hx hu v)
  linarith only [mul_le_mul_of_nonneg_left (vertex_floor hn v h) hx.le]

theorem unrestricted_gap :
    min (gap hn hm x u) (3*x/64) ≤ Variational.gap (form hn hm .full x u) := by
  let p := fullProblem hN hm hx hu
  let q := physicalProblem hN hm hx hu
  change min (Variational.gap q.Q) _ ≤ Variational.gap p.Q
  have ep : Variational.first p.Q = p.level 0 ∧ Variational.second p.Q = p.level 1 :=
    Variational.levels p.diagonal.discrete
  have eq : Variational.first q.Q = q.level 0 ∧ Variational.second q.Q = q.level 1 :=
    Variational.levels q.diagonal.discrete
  rw [Variational.gap,Variational.gap,ep.1,ep.2,eq.1,eq.2]
  by_cases h : (p.vector 1).val ∈ invariant hn
  · exact min_le_of_left_le (sub_le_sub (invariant_second hN hm hx hu h)
      (same_bottom hN hm hx hu).ge)
  apply min_le_of_right_le
  change ¬∀ g, pull hn g (p.vector 1).val = (p.vector 1).val at h
  obtain ⟨g,hg⟩ := not_forall.mp h
  let w := p.vector 1
  let v := gaugeAct hn g w - w
  have ne : v ≠ 0 := sub_ne_zero.mpr fun e => hg (congrArg Subtype.val e)
  have k : 3*x/64 * ‖v‖^2 ≤ p.Q v - Variational.first p.Q * ‖v‖^2 :=
    charged_sector hn hN hm hx hu v (orthogonal_difference hn g _)
  have r : p.Q v = p.level 1 * ‖v‖^2 := difference_rayleigh hN hm hx hu g
  rw [ep.1,r,← sub_mul] at k
  exact le_of_mul_le_mul_right k (sq_pos_of_pos (norm_pos_iff.mpr ne))

end KSVacuum.Physical
