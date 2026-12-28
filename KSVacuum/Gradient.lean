import KSVacuum.Multiscale

/-!
# Nonlinear part of Lemma 2

The first bound holds on every differentiable periodic curve of unit
links. Any infinitesimal gauge may be subtracted from its input velocity.
The second bound specializes to left angular perturbations, including the
factor 1/2 in the speed of an angle generator.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum

theorem two_inner_bound (a b v w : ℍ) :
    (inner ℝ a v + inner ℝ b w)^2 ≤ (‖a‖^2+‖b‖^2)*(‖v‖^2+‖w‖^2) := by
  rw [← sq_abs]
  have h := (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm a v) (abs_real_inner_le_norm b w))
  apply (pow_le_pow_left₀ (abs_nonneg _) h 2).trans
  nlinarith [sq_nonneg (‖a‖*‖w‖-‖b‖*‖v‖)]

theorem initial_row_le {N : ℕ} (hn : 0 < N) (A : Links) (i : Axis) :
    ∑ k ∈ Finset.range N, ‖A (move 0 i k) i‖^2 ≤ Linear.linkEnergy N A i := by
  rw [Linear.linkEnergy_eq]
  let j : Fin N := ⟨0, hn⟩
  have h := Finset.single_le_sum
    (f := fun b : Fin N => ∑ k ∈ Finset.range N, ‖A (move (transverse i b.val) i k) i‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  simpa [j, transverse] using h

def barePin (N : ℕ) (A : Links) : ℝ :=
  2 * (‖winding A N .x - 1‖^2 + ‖winding A N .y - 1‖^2)

namespace Moving
variable {U : Curve} {φ : Frame} {N : ℕ}

theorem winding_energy (hu : Moving N U) (hg : GaugeRate N φ) (hn : 0 < N) (i : Axis) :
    ‖velocity (fun t => winding (U t) N i) (φ 0) (φ 0)‖^2 ≤
      N * Linear.linkEnergy N (tangent U φ) i := by
  have h := hu.segment_energy φ 0 i N
  rw [hg.periodic] at h
  exact h.trans (mul_le_mul_of_nonneg_left (initial_row_le hn _ _) (by positivity))

theorem barePin_deriv (hu : Moving N U) (hg : GaugeRate N φ) (hn : 0 < N) :
    ∃ d, HasDerivAt (fun t => barePin N (U t)) d 0 ∧
      d^2 ≤ 8 * N * barePin N (U 0) * energy N (tangent U φ) := by
  let a := fun i => winding (U 0) N i - 1
  let v := fun i => velocity (fun t => winding (U t) N i) (φ 0) (φ 0)
  have hd (i : Axis) : HasDerivAt (fun t => ‖winding (U t) N i - 1‖^2)
      (2 * inner ℝ (a i) (v i)) 0 := (hu.on_segment 0 i N).dist_deriv (hg.skew 0)
  refine ⟨_, ((hd .x).fun_add (hd .y)).const_mul 2, ?_⟩
  have hv : ‖v .x‖^2 + ‖v .y‖^2 ≤ N * energy N (tangent U φ) := by
    rw [energy, mul_add]
    exact add_le_add (hu.winding_energy hg hn .x) (hu.winding_energy hg hn .y)
  have h := (two_inner_bound (a .x) (a .y) (v .x) (v .y)).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  change _ ≤ 8 * N * (2 * (‖a .x‖^2 + ‖a .y‖^2)) * _
  linarith

end Moving

theorem Plan.History.pin_deriv {N M D : ℕ} {r : Plan N M} {U : Curve} {φ : Frame}
    {p : Profile} {δ : ℕ → ℝ} (h : r.History p (U 0) δ) (hd : r.Pitches D)
    (hu : Moving N U) (hg : GaugeRate N φ) (hm : 0 < M) :
    ∃ d, HasDerivAt (fun t => r.pin p (U t)) d 0 ∧
      d^2 ≤ 8 * M * r.loss * Real.exp (growth D * ∑ j ∈ Finset.range r.depth, δ j) *
        r.pin p (U 0) * energy N (tangent U φ) := by
  obtain ⟨ho, ψ, hψ, he⟩ := h.final_rate hd hu hg
  obtain ⟨d, hder, hb⟩ := ho.barePin_deriv hψ hm
  refine ⟨d, hder, hb.trans ?_⟩
  have hp := (r.pin_bounds p hu.unitary.ball).1
  change 8 * M * r.pin p (U 0) * _ ≤ _
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8 * M * r.pin p (U 0))).trans
  exact le_of_eq (by ring)

theorem pinN_directional (m : ℕ) (hm : 1 < m) {N : ℕ} (hn : 0 < N)
    {p : Profile} {U : Curve} {φ : Frame} {δ : ℕ → ℝ}
    (hu : Moving N U) (hg : GaugeRate N φ)
    (hh : (Plan.manuscript m hm N).2.History p (U 0) δ) :
    ∃ d, HasDerivAt (fun t => pinN m hm N p (U t)) d 0 ∧
      d^2 ≤ 512 * m * Real.exp (growth (m^2) *
        ∑ j ∈ Finset.range (Plan.manuscript m hm N).2.depth, δ j) *
      pinN m hm N p (U 0) * energy N (tangent U φ) := by
  let r := (Plan.manuscript m hm N).2
  obtain ⟨hd, hl⟩ := Plan.manuscript_cost m hm N
  obtain ⟨d, ht, h⟩ := hh.pin_deriv hd hu hg (Plan.manuscript_positive m hm N hn)
  refine ⟨d, ht, h.trans ?_⟩
  have hM : ((Plan.manuscript m hm N).1 : ℝ) ≤ 32 * m := by
    exact_mod_cast Plan.manuscript_final m hm N
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _ _)
  apply mul_le_mul_of_nonneg_right _ (r.pin_bounds p hu.unitary.ball).1
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc
    _ ≤ 8 * (32 * (m : ℝ)) * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hl r.loss_nonneg (by positivity)
    _ = _ := by ring

/-- Left angular velocities, with a periodic field of pure imaginary generators. -/
def perturb (A V : Links) : Curve := fun t v i => expLinks V t v i * A v i

@[simp] theorem perturb_zero (A V : Links) : perturb A V 0 = A := by
  funext v i
  simp [perturb, expLinks]

theorem perturb_moving {N : ℕ} {A V : Links} (ha : Unitary A) (hp : Periodic N A)
    (hv : Angular V) (vp : Periodic N V) : Moving N (perturb A V) := by
  constructor
  · intro t v i
    funext j
    simp only [perturb, expLinks, hp v i, vp v i]
  · intro v i
    refine ⟨(((expLinks_varies hv v i).deriv).mul_const (A v i)).differentiableAt,
      Filter.Eventually.of_forall ?_⟩
    intro t
    rw [perturb, norm_mul, expLinks_unitary hv, ha, one_mul]

theorem perturb_speed {A V : Links} (ha : Unitary A) (hv : Angular V) (v : Site) (i : Axis) :
    ‖tangent (perturb A V) 0 v i‖ = (1/2:ℝ) * ‖V v i‖ := by
  have e := ((expLinks_varies hv v i).deriv.mul_const (A v i)).deriv
  simp only [tangent, perturb, velocity, Pi.zero_apply, zero_mul, mul_zero, sub_zero, e,
    Pi.smul_apply, norm_mul, ha v i, mul_one, norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]

theorem perturb_energy (N : ℕ) {A V : Links} (ha : Unitary A) (hv : Angular V) :
    energy N (tangent (perturb A V) 0) = energy N V / 4 := by
  simp only [energy, Linear.linkEnergy, perturb_speed ha hv, mul_pow, ← Finset.mul_sum]
  ring

/-- The dual gradient inequality in angle units, valid for all periodic
angular directions V, with explicit constants depending only on m. -/
theorem pinN_gradient (m : ℕ) (hm : 1 < m) {N : ℕ} (hn : 0 < N)
    {p : Profile} {A V : Links} {δ : ℕ → ℝ} (ha : Unitary A) (hp : Periodic N A)
    (hh : (Plan.manuscript m hm N).2.History p A δ) (hv : Angular V) (vp : Periodic N V) :
    ∃ d, HasDerivAt (fun t => pinN m hm N p (perturb A V t)) d 0 ∧
      d^2 ≤ 128 * m * Real.exp (growth (m^2) *
        ∑ j ∈ Finset.range (Plan.manuscript m hm N).2.depth, δ j) *
      pinN m hm N p A * energy N V := by
  have h0 := perturb_moving ha hp hv vp
  obtain ⟨d, ht, he⟩ := pinN_directional m hm hn (p := p) (δ := δ) h0
    (GaugeRate.zero N) (by rw [perturb_zero]; exact hh)
  rw [perturb_zero, perturb_energy N ha hv] at he
  exact ⟨d, ht, he.trans_eq (by ring)⟩

end KSVacuum
