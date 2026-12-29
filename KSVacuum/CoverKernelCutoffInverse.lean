import KSVacuum.VarianceRootPull

/-!
# Changing the auxiliary stationary radius and the local inverse chart
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Perturbed.Variance.Roots

open Filter Topology Metric
open Hessian Hessian.Coordinates Perturbed.Radial
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I]
  {G : Hessian.Grid (I × Fin 3)} {f : Space I → ℝ}
  {α V c M L R M' L' S : ℝ} {k : ℕ}
  (a : Well G α c M V R L k f) (b : Well G α c M' V S L' k f)
  (r : 0 < R) (s : R ≤ cubeSize V α c M L k)
  (r' : 0 < S) (s' : S ≤ cubeSize V α c M' L' k)

include a b

omit [DecidableEq I] in
/-- The smaller closed ball supplies a stationary point in both balls.
Uniqueness in the larger ball identifies the two choices. -/
theorem same_point : Coordinates.point R f = Coordinates.point S f := by
  rcases le_total R S with h | h
  · exact b.identify (closedBall_subset_closedBall h a.basin.mem) a.stationary
  exact (a.identify (closedBall_subset_closedBall h b.basin.mem) b.stationary).symm

include r s s'

private theorem same_inverse_le (h : R ≤ S) :
    inverseField R f =ᶠ[𝓝 0] inverseField S f := by
  have y := a.clip_pos r
  have hb := a.averaged_family
  have h₀ := (contractions r.le s).2
  have h₁ := (contractions (r.le.trans h) s').2
  have avg : averaged R f = averaged S f := by
    unfold averaged
    rw [same_point a b]
  filter_upwards [closedBall_mem_nhds (0 : Space I)
    (show 0 < 2*clipRadius V α c M R k by positivity)] with w hw
  obtain ⟨x,hx,rfl⟩ := hb.inner_preimage h₀ (half_pos r) hw
  have hx' : x ∈ closedBall 0 (S/2) :=
    closedBall_subset_closedBall (by linarith only [h] : R/2 ≤ S/2) (ball_subset_closedBall hx)
  rw [inverseField,inverseField,back_eq (hb.inverse h₀).1 (ball_subset_closedBall hx),
    avg,back_eq (b.averaged_family.inverse h₁).1 hx']

include r'

/-- Although the inverse functions are defined using different closed balls,
their germs around the origin coincide. -/
theorem same_inverse : inverseField R f =ᶠ[𝓝 0] inverseField S f := by
  rcases le_total R S with h | h
  · exact same_inverse_le a b r s s' h
  exact (same_inverse_le b a r' s' s h).symm

end KSVacuum.Perturbed.Variance.Roots
