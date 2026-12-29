import KSVacuum.MicroEulerTravel

/-!
# The interaction part of the action is linear in time per spatial plaquette
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}

theorem potential_range {A B : RealField N M} {m : ℝ}
    (h : Near r A B (uniform N M m)) (u : Short r) :
    0 ≤ potentialAt r A (B,m) ∧ potentialAt r A (B,m) ≤ 8*(N:ℝ)*M := by
  let p := trajectory r A B (uniform N M m)
  have k (t : I) : 0 ≤ potential p t ∧ potential p t ≤ 8*(N:ℝ)*M := by
    rw [potential_apply]
    have e := spatialPotential_range (asState (p t))
    change 0 ≤ ambientPotential (actual (asState (p t))) ∧
      ambientPotential (actual (asState (p t))) ≤ 8*(N:ℝ)*M at e
    rwa [actual_asState (h.sphere u t)] at e
  change 0 ≤ total (potential p) ∧ total (potential p) ≤ _
  constructor
  · rw [total_apply]
    exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => (k _).1)
  have b : ‖potential p‖ ≤ 8*(N:ℝ)*M :=
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (k t).1]
      exact (k t).2
  exact (le_abs_self _).trans (((primitive (potential p)).norm_coe_le_norm 1).trans
    ((primitive_norm _).trans b))

theorem Near.cost_difference (h : Near r (actual X) (actual Y) (uniform N M (s^2))) (u : Short r) :
    0 ≤ cost r (s^2) (actual X) (actual Y) - sigma X Y ∧
    cost r (s^2) (actual X) (actual Y) - sigma X Y ≤ s^2*(8*(N:ℝ)*M) := by
  have q : Near r (actual X) (actual Y) (uniform N M 0) := h.free
  have a := q.support u le_rfl h
  have b := h.support u (sq_nonneg _) q
  rw [endpointTerm_self,zero_add,sub_zero,h.free_cost u] at a
  rw [endpointTerm_self,zero_add,zero_sub,neg_mul,h.free_cost u] at b
  refine ⟨(mul_nonneg (sq_nonneg _) (potential_range h u).1).trans a,?_⟩
  have c := mul_le_mul_of_nonneg_left (potential_range q u).2 (sq_nonneg s)
  linarith only [b,c]

theorem Near.excess_size (h : Near r (actual X) (actual Y) (uniform N M (s^2))) (u : Short r)
    (p : 0 < s) : |energy r s X Y - sigma X Y / s| ≤ 8*(N:ℝ)*M*s := by
  obtain ⟨a,b⟩ := h.cost_difference u
  rw [energy,principal,← sub_div,abs_of_nonneg (div_nonneg a p.le),div_le_iff₀ p]
  exact b.trans_eq (by ring)

end KSVacuum.Physical.MicroEuler
