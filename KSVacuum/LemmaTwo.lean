import KSVacuum.Gradient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Lemma 2 for the manuscript plan

The curvature input uses the radius-two round distance. The gradient
norm is expressed dually, as the supremum over angular velocities of
Euclidean norm at most one. All constants are explicit.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum

def roundDistance (q : ℍ) : ℝ := 2 * Real.arccos q.re

theorem chord_identity {q : ℍ} (hq : ‖q‖ = 1) :
    ‖q-1‖ = 2 * Real.sin (roundDistance q / 4) := by
  have hr := abs_real_inner_le_norm q (1:ℍ)
  rw [Quaternion.inner_def, star_one, mul_one, hq, norm_one, one_mul, abs_le] at hr
  let θ := Real.arccos q.re / 2
  have hθ : 0 ≤ θ := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have hθ' : θ ≤ Real.pi/2 := by unfold θ; linarith [Real.arccos_le_pi q.re]
  have hc : Real.cos (2*θ) = q.re := by
    rw [show 2*θ = Real.arccos q.re by unfold θ; ring, Real.cos_arccos hr.1 hr.2]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ (hθ'.trans (by linarith [Real.pi_pos]))
  have e : ‖q-1‖ = 2 * Real.sin θ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← trace_distance hq, fundTrace]
    linarith [Real.sin_sq_add_cos_sq θ, Real.cos_two_mul' θ]
  rwa [show roundDistance q / 4 = θ by unfold θ roundDistance; ring]

theorem chord_round {q : ℍ} (hq : ‖q‖ = 1) :
    2 * ‖q-1‖ ≤ roundDistance q ∧ roundDistance q ≤ Real.pi * ‖q-1‖ := by
  let θ := Real.arccos q.re / 2
  have hθ : 0 ≤ θ := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have hθ' : θ ≤ Real.pi/2 := by unfold θ; linarith [Real.arccos_le_pi q.re]
  have e : ‖q-1‖ = 2 * Real.sin θ := by
    rw [chord_identity hq,show roundDistance q / 4 = θ by unfold θ roundDistance; ring]
  have hl := Real.mul_le_sin hθ hθ'
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hl
  rw [e, roundDistance, show Real.arccos q.re = 2 * θ by unfold θ; ring]
  constructor <;> linarith [Real.sin_le hθ]

/-- Only the exact blocked inputs are tested. Index zero is the final
input and `r.depth - 1` is the microscopic input for a nonempty plan. -/
def Plan.RoundHistory {N M : ℕ} (r : Plan N M) (U : Links) (δ : ℕ → ℝ) : Prop :=
  match r with
  | .done => True
  | .step s tail =>
    (∀ v, roundDistance (plaquette U v) ≤ δ tail.depth) ∧
      tail.RoundHistory (s.block Profile.exactRule U) δ

theorem Plan.RoundHistory.history {N M D : ℕ} {r : Plan N M} {U : Links} {δ : ℕ → ℝ}
    (h : r.RoundHistory U δ) (hu : Unitary U) (hd : r.Pitches D)
    (hs : ∀ j < r.depth, 4 * (D : ℝ)^2 * δ j ≤ 1/4) (p : Profile) :
    r.History p U δ := by
  induction r generalizing U with
  | done => trivial
  | step s tail ih =>
    rw [Plan.RoundHistory] at h
    rw [Plan.Pitches] at hd
    rw [Plan.depth] at hs
    have hc : Curvature U (δ tail.depth) := by
      intro v
      linarith [(chord_round (plaquette_unitary hu v)).1, h.1 v, norm_nonneg (plaquette U v - 1)]
    have hr : s.Regular (δ tail.depth) := by
      unfold Grid.Regular Grid.radiusError
      apply le_trans _ (hs tail.depth (Nat.lt_succ_self _))
      have h0 := hc.nonneg
      gcongr
      exact hd.1
    refine ⟨hc, hr, ?_⟩
    rw [s.block_agrees hu hc hr p]
    exact ih h.2 (s.block_exact_unitary hu) hd.2 (fun i hi => hs i (by omega))

def angularSlopes (N : ℕ) (F : Links → ℝ) (U : Links) : Set ℝ :=
  {z | ∃ V : Links, Angular V ∧ Periodic N V ∧ energy N V ≤ 1 ∧
       z = (deriv (fun t => F (perturb U V t)) 0)^2}

def gradientSq (N : ℕ) (F : Links → ℝ) (U : Links) : ℝ := sSup (angularSlopes N F U)

theorem angularSlopes_nonempty (N : ℕ) (F : Links → ℝ) (U : Links) :
    (angularSlopes N F U).Nonempty := by
  refine ⟨_, 0, ?_, ?_, ?_, rfl⟩
  · intro _ _; rfl
  · intro _ _; rfl
  · simp [energy, Linear.linkEnergy]

theorem lemma_two_gradient (m : ℕ) (hm : 1 < m) {N : ℕ} (hn : 0 < N)
    (p : Profile) {A : Links} {δ : ℕ → ℝ} (ha : Unitary A) (hp : Periodic N A)
    (hh : (Plan.manuscript m hm N).2.RoundHistory A δ)
    (hs : ∀ j < (Plan.manuscript m hm N).2.depth, 4 * ((m^2 : ℕ) : ℝ)^2 * δ j ≤ 1/4) :
    gradientSq N (pinN m hm N p) A ≤ 128 * m * Real.exp (growth (m^2) *
      ∑ j ∈ Finset.range (Plan.manuscript m hm N).2.depth, δ j) * pinN m hm N p A := by
  apply csSup_le (angularSlopes_nonempty N _ _)
  rintro z ⟨V,hv,vp,hv1,rfl⟩
  have hist := hh.history ha (Plan.manuscript_cost m hm N).1 hs p
  obtain ⟨d, hd, hle⟩ := pinN_gradient m hm hn ha hp hist hv vp
  rw [hd.deriv]
  have h0 : 0 ≤ pinN m hm N p A := ((Plan.manuscript m hm N).2.pin_bounds p ha.ball).1
  exact hle.trans (mul_le_of_le_one_right (by positivity) hv1)

/-- Linear estimates in each direction. The derivative is in quaternion
coordinates, explaining the angular conversion factor on the right. -/
theorem lemma_two_linear (m : ℕ) (hm : 1 < m) {N : ℕ} (hn : 0 < N)
    (p : Profile) (i : Axis) :
    let r := (Plan.manuscript m hm N).2
    (∀ A : Links, Angular A →
      HasDerivAt (fun t => r.period p (expLinks A t) i) ((1/2:ℝ) • Linear.B r A i) 0) ∧
    (∀ φ : Frame, Periodic N φ → Linear.B r (Linear.gradient φ) i = 0) ∧
    (∀ z : Axis → ℍ, Linear.B r (fun _ j => (N : ℝ)⁻¹ • z j) i = z i) ∧
    (∀ A : Links, Periodic N A → ‖Linear.B r A i‖^2 ≤
      32 * (m : ℝ) * Linear.linkEnergy N A i) :=
  ⟨fun _ h => period_derivative _ p h i, fun _ h => Linear.B_gradient _ h i,
    fun z => Linear.B_period_units _ hn z i, fun _ h => Linear.B_uniform m hm hn h i⟩

end KSVacuum
