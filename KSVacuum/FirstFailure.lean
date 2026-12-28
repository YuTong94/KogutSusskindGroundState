import KSVacuum.CorrectedCurve

/-!
# First failing spatial scale, §6.3

Sizes are the link counts per side. At spacing r this is x/r.
We charge the fourth power of the count of the first failing input.
The argument never pays the fourth power of the microscopic count
when the first failure occurs at a coarser level.
-/

noncomputable section
open Real
namespace KSVacuum
namespace Plan

def inputs {N M : ℕ} (r : Plan N M) : Finset ℕ :=
  match r with
  | .done => ∅
  | @step N _ _ _ tail => insert N tail.inputs

def failure {N M : ℕ} (r : Plan N M) (A : Links) (δ : ℕ → ℝ) (k : ℕ) : Prop :=
  match r with
  | .done => False
  | @step N _ _ s tail =>
    let pass := Curvature A (δ tail.depth) ∧ s.Regular (δ tail.depth)
    (N = k ∧ ¬ pass) ∨ (pass ∧ tail.failure (s.block Smoothing.profile A) δ k)

open scoped Classical in
def penalty {N M : ℕ} (r : Plan N M) (A : Links) (δ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ r.inputs, if r.failure A δ k then (k:ℝ)^4 else 0

variable {N M D k : ℕ} {r : Plan N M} {δ : ℕ → ℝ} {A : Links}

theorem inputs_card (r : Plan N M) : r.inputs.card ≤ r.depth := by
  induction r with
  | done => simp [inputs, depth]
  | step s tail ih =>
    rw [inputs, depth]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih _)

theorem history_or_failure (r : Plan N M) (A : Links) (δ : ℕ → ℝ) :
    r.History Smoothing.profile A δ ∨ ∃ k ∈ r.inputs, r.failure A δ k := by
  induction r generalizing A with
  | done => exact Or.inl trivial
  | @step N K M s tail ih =>
    rw [History, inputs]
    by_cases e : Curvature A (δ tail.depth) ∧ s.Regular (δ tail.depth)
    · rcases ih (s.block Smoothing.profile A) with h | ⟨k,hk,h⟩
      · exact .inl ⟨e.1,e.2,h⟩
      · exact .inr ⟨k,Finset.mem_insert_of_mem hk,.inr ⟨e,h⟩⟩
    · exact .inr ⟨N,Finset.mem_insert_self _ _,.inl ⟨rfl,e⟩⟩

theorem penalty_nonneg (r : Plan N M) (A : Links) (δ : ℕ → ℝ) : 0 ≤ r.penalty A δ := by
  classical
  exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)

theorem failure_cost (hk : k ∈ r.inputs) (hf : r.failure A δ k) :
    (k:ℝ)^4 ≤ r.penalty A δ := by
  classical
  unfold penalty
  have e := Finset.single_le_sum
    (f := fun i => if r.failure A δ i then (i:ℝ)^4 else 0)
    (fun _ _ => by split <;> positivity) hk
  rwa [ite_eq_left hf] at e

theorem penalty_zero (h : r.History Smoothing.profile A δ) : r.penalty A δ = 0 := by
  have e (k : ℕ) : ¬ r.failure A δ k := by
    induction r generalizing A with
    | done => exact not_false
    | step s tail ih =>
      rw [History] at h
      rintro (⟨_,k⟩ | ⟨_,k⟩)
      · exact k ⟨h.1,h.2.1⟩
      · exact ih h.2.2 k
  simp [penalty, e]

theorem loss_one (r : Plan N M) : 1 ≤ r.loss := by
  induction r with
  | done => exact le_rfl
  | step s tail ih => exact one_le_mul_of_one_le_of_one_le s.loss_range.1 ih

theorem failure_deriv {U : Curve} {φ : Frame} (h : r.failure (U 0) δ k)
    (hn : 0 < N) (hr : r.Large) (hd : r.Pitches D)
    (hδ : ∀ j, 0 ≤ δ j) (hu : Moving N U) (hg : GaugeRate N φ) :
    (deriv (fun t => r.pin Smoothing.profile (U t)) 0)^2 ≤
      256 * (k:ℝ)^4 * r.loss * exp (growth D * ∑ j ∈ Finset.range r.depth, δ j) *
      energy N (tangent U φ) := by
  induction r generalizing U φ with
  | done => exact False.elim h
  | @step N K M s tail ih =>
    rw [failure] at h
    rw [Large] at hr
    rw [Pitches] at hd
    rcases h with ⟨rfl,_⟩ | ⟨⟨hc,hs⟩,ht⟩
    · apply (hu.crude_deriv hg hn (r := step s tail) ⟨hr.1,hr.2⟩).trans
      apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _)
      have hl := (step s tail).loss_one
      have he : 1 ≤ exp (growth D * ∑ j ∈ Finset.range (step s tail).depth, δ j) :=
        one_le_exp_iff.mpr (mul_nonneg (by unfold growth; positivity)
          (Finset.sum_nonneg (fun j _ => hδ j)))
      exact (le_mul_of_one_le_right (by positivity) hl).trans
        (le_mul_of_one_le_right (mul_nonneg (by positivity) (zero_le_one.trans hl)) he)
    · have e := ih (U := s.output Smoothing.profile U) (φ := s.nextRate U φ) ht
        s.pos hr.2 hd.2 (s.moving_output _ hu hc hs) (s.on_rate hu hg)
      have f := s.step_exp hu hg Smoothing.profile hc hs hd.1
      apply e.trans
      have hl := tail.loss_nonneg
      apply (mul_le_mul_of_nonneg_left f (by positivity :
        0 ≤ 256 * (k:ℝ)^4 * tail.loss * exp (growth D * ∑ j ∈ Finset.range tail.depth, δ j))).trans
      rw [loss, depth, Finset.sum_range_succ, mul_add, Real.exp_add]
      exact le_of_eq (by ring)

end Plan

theorem physicalPin_failure_bound (m : ℕ) (hm : 1 < m) (hm' : 36 ≤ m)
    {N : ℕ} (hn : 0 < N) {x : ℝ} (hx : 0 < x) {A : Links}
    (ha : Unitary A) (hp : Periodic N A) {δ : ℕ → ℝ} (hδ : ∀ j, 0 ≤ δ j) :
    let r := (Plan.manuscript m hm N).2
    let C := 128 * exp (growth (m^2) * ∑ j ∈ Finset.range r.depth, δ j)
    x * (linkDirections hn A).gradientSq (physicalPin m hm N x) ≤
      C * m * physicalPin m hm N x A + C / x * r.penalty A δ := by
  let r := (Plan.manuscript m hm N).2
  let E := exp (growth (m^2) * ∑ j ∈ Finset.range r.depth, δ j)
  have he : 0 < E := exp_pos _
  change _ ≤ 128 * E * m * physicalPin m hm N x A + 128 * E / x * r.penalty A δ
  rcases r.history_or_failure A δ with h | ⟨k,hk,hf⟩
  · rw [Plan.penalty_zero h, mul_zero, add_zero]
    exact (physicalPin_gradient m hm hn hx ha hp h).trans_eq (by unfold E r; ring)
  have hpin := (physicalPin_bounds m hm hx (N := N) ha.ball).1
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  rw [div_mul_eq_mul_div]
  apply physicalPin_partials m hm hn hx
  intro V hv vp
  have hmov := perturb_moving ha hp hv vp
  have ec := Plan.manuscript_cost m hm N
  have h' : r.failure (perturb A V 0) δ k := by rwa [perturb_zero]
  have e := Plan.failure_deriv h' hn (Plan.manuscript_large m hm hm' _) ec.1 hδ hmov (GaugeRate.zero N)
  rw [perturb_energy N ha hv] at e
  have hd : DifferentiableAt ℝ (fun t => pinN m hm N Smoothing.profile (perturb A V t)) 0 := by
    have hlink : SmoothLinks (perturb A V) := by
      intro v i
      have he' : ContDiff ℝ 4 (NormedSpace.exp : Quaternion ℝ → Quaternion ℝ) :=
        contDiff_iff_contDiffAt.mpr fun q => (NormedSpace.exp_analytic q).contDiffAt
      exact (he'.comp (contDiff_id.smul contDiff_const)).mul contDiff_const
    exact (hlink.on_pin r).differentiable (by norm_num) 0
  refine ⟨_,hd.hasDerivAt,e.trans ?_⟩
  have h₁ : (k:ℝ)^4 * r.loss ≤ r.penalty A δ * 2 :=
    mul_le_mul (Plan.failure_cost hk hf) ec.2 r.loss_nonneg (r.penalty_nonneg A δ)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg he.le (energy_nonneg N V))
  unfold E at *
  linarith only [h₂]

end KSVacuum
