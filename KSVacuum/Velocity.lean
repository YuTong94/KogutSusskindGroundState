import KSVacuum.RegularBlock

/-!
# Differentiating transports modulo infinitesimal gauges

For a curve f between two vertices, subtract the infinitesimal gauge with
generators l and r at its endpoints. The resulting derivative obeys the
product and reversal rules. Normalization discards a radial component.
-/

noncomputable section
open scoped Quaternion
open Filter Topology
namespace KSVacuum

abbrev Path := ℝ → ℍ

def Skew (a : ℍ) : Prop := star a = -a

theorem Skew.zero : Skew 0 := by simp [Skew]

theorem Skew.add {a b : ℍ} (ha : Skew a) (hb : Skew b) : Skew (a+b) := by
  rw [Skew, star_add, ha, hb, neg_add]

theorem Skew.average {ι : Type*} [Fintype ι] {g : ι → ℍ} (h : ∀ i, Skew (g i)) :
    Skew (avg g) := by
  unfold Skew at *
  simp only [avg, Quaternion.star_smul, star_sum, h, Finset.sum_neg_distrib, smul_neg]

def velocity (f : Path) (l r : ℍ) : ℍ :=
  deriv f 0 - (l * f 0 - f 0 * r)

def generator (f : Path) (l r : ℍ) : ℍ := velocity f l r * star (f 0)

structure Motion (f : Path) : Prop where
  diff : DifferentiableAt ℝ f 0
  sphere : ∀ᶠ t in 𝓝 (0:ℝ), ‖f t‖ = 1

namespace Motion
variable {f g : Path} {l r : ℍ}

theorem one : Motion (fun _ => 1) :=
  ⟨differentiableAt_const _, Eventually.of_forall fun _ => norm_one⟩

theorem unit (hf : Motion f) : ‖f 0‖ = 1 := hf.sphere.self_of_nhds

theorem mul (hf : Motion f) (hg : Motion g) : Motion (fun t => f t * g t) := by
  refine ⟨hf.diff.fun_mul hg.diff, ?_⟩
  filter_upwards [hf.sphere, hg.sphere] with t ht hu
  rw [norm_mul, ht, hu, one_mul]

theorem reverse (hf : Motion f) : Motion (fun t => star (f t)) := by
  refine ⟨reversal.differentiableAt.comp 0 hf.diff, ?_⟩
  filter_upwards [hf.sphere] with t ht
  rw [Quaternion.norm_star, ht]

theorem deriv_reverse (hf : Motion f) :
    deriv (fun t => star (f t)) 0 = star (deriv f 0) :=
  (reversal.hasFDerivAt.comp_hasDerivAt 0 hf.diff.hasDerivAt).deriv

theorem velocity_mul (hf : Motion f) (hg : Motion g) (l m r : ℍ) :
    velocity (fun t => f t * g t) l r = velocity f l m * g 0 + f 0 * velocity g m r := by
  simp only [velocity, (hf.diff.hasDerivAt.fun_mul hg.diff.hasDerivAt).deriv, sub_mul,
    mul_sub, mul_assoc]
  abel

theorem velocity_mul_le (hf : Motion f) (hg : Motion g) (l m r : ℍ) :
    ‖velocity (fun t => f t * g t) l r‖ ≤ ‖velocity f l m‖ + ‖velocity g m r‖ := by
  rw [hf.velocity_mul hg l m r]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, hf.unit, hg.unit, mul_one, one_mul]

theorem velocity_reverse (hf : Motion f) (hl : Skew l) (hr : Skew r) :
    velocity (fun t => star (f t)) r l = star (velocity f l r) := by
  unfold Skew at hl hr
  simp only [velocity, hf.deriv_reverse, star_sub, star_mul, hl, hr, mul_neg, neg_mul]
  abel

theorem derivative_tangent (hf : Motion f) : Skew (deriv f 0 * star (f 0)) := by
  have e := (hf.diff.hasDerivAt.fun_mul hf.reverse.diff.hasDerivAt)
  have hconst : HasDerivAt (fun t => f t * star (f t)) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (1:ℍ)).congr_of_eventuallyEq
    filter_upwards [hf.sphere] with t ht
    exact unit_star ht
  have h := e.unique hconst
  rw [hf.deriv_reverse] at h
  rw [Skew, star_mul, star_star]
  exact eq_neg_of_add_eq_zero_right h

theorem skew_generator (hf : Motion f) (hl : Skew l) (hr : Skew r) :
    Skew (generator f l r) := by
  have e := hf.derivative_tangent
  unfold Skew at *
  rw [generator, velocity, sub_mul, sub_mul, mul_assoc l, unit_star hf.unit, mul_one,
    star_sub, e, star_sub, hl, star_mul, star_mul, star_star, hr, neg_mul, mul_neg,
    ← mul_assoc]
  abel

theorem velocity_tangent (hf : Motion f) (hl : Skew l) (hr : Skew r) :
    inner ℝ (velocity f l r) (f 0) = 0 := by
  rw [Quaternion.inner_def]
  exact Quaternion.star_eq_neg.mp (hf.skew_generator hl hr)

theorem norm_generator (hf : Motion f) (l r : ℍ) :
    ‖generator f l r‖ = ‖velocity f l r‖ := by
  rw [generator, norm_mul, Quaternion.norm_star, hf.unit, mul_one]

theorem generator_apply (hf : Motion f) (l r : ℍ) :
    generator f l r * f 0 = velocity f l r := by
  rw [generator, mul_assoc, star_unit hf.unit, mul_one]

theorem generator_reverse (hf : Motion f) (hl : Skew l) (hr : Skew r) :
    star (velocity f l r) = -(star (f 0) * generator f l r) := by
  have e := congrArg star (hf.generator_apply l r)
  rw [star_mul, hf.skew_generator hl hr, mul_neg] at e
  exact e.symm

theorem dist_deriv (hf : Motion f) (hl : Skew l) :
    HasDerivAt (fun t => ‖f t - 1‖^2) (2 * inner ℝ (f 0 - 1) (velocity f l l)) 0 := by
  have k : inner ℝ (f 0 - 1) (velocity f l l) = inner ℝ (f 0 - 1) (deriv f 0) := by
    have e1 := hf.velocity_tangent hl hl
    have e2 : inner ℝ (deriv f 0) (f 0) = 0 := by
      rw [Quaternion.inner_def]
      exact Quaternion.star_eq_neg.mp hf.derivative_tangent
    rw [real_inner_comm, real_inner_comm (deriv f 0) _, inner_sub_right, inner_sub_right, e1, e2]
    simp only [velocity, Quaternion.inner_def, star_one, mul_one, Quaternion.re_sub,
      Quaternion.re_mul]
    ring
  rw [k]
  exact (hf.diff.hasDerivAt.sub_const 1).norm_sq

end Motion

namespace Profile
variable (p : Profile) {f : Path} (s : Path) (hf : DifferentiableAt ℝ f 0)
  (hb : 3/5 < ‖f 0‖)

include hb hf in
theorem motion_normalize : Motion (fun t => p.normalize (f t) (s t)) := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 3/5 < ‖f t‖ :=
    continuousAt_const.eventually_lt hf.continuousAt.norm hb
  have hn : f 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨?_, ?_⟩
  · have e := (hf.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)
    apply (e.smul hf).congr_of_eventuallyEq
    filter_upwards [he] with t ht
    exact p.normalize_high _ _ ht.le
  · filter_upwards [he] with t ht
    have hp : 0 < ‖f t‖ := by linarith
    rw [p.normalize_high _ _ ht.le, norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']

include hb hf in
theorem velocity_normalize_le {l r : ℍ} (hl : Skew l) (hr : Skew r) :
    ‖f 0‖ * ‖velocity (fun t => p.normalize (f t) (s t)) l r‖ ≤ ‖velocity f l r‖ := by
  let z : Path := fun t => p.normalize (f t) (s t)
  let a : ℝ → ℝ := fun t => ‖f t‖
  have hz : Motion z := p.motion_normalize s hf hb
  have ha : DifferentiableAt ℝ a 0 := hf.norm ℝ (norm_pos_iff.mp (by linarith))
  have e : f =ᶠ[𝓝 0] (fun t => a t • z t) := by
    filter_upwards [continuousAt_const.eventually_lt hf.continuousAt.norm hb] with t ht
    have hp : 0 < ‖f t‖ := by linarith
    change f t = ‖f t‖ • p.normalize (f t) (s t)
    rw [p.normalize_high _ _ ht.le, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have de := ((ha.hasDerivAt.fun_smul hz.diff.hasDerivAt).congr_of_eventuallyEq e).deriv
  have v : velocity f l r = a 0 • velocity z l r + deriv a 0 • z 0 := by
    rw [velocity, de, e.self_of_nhds, mul_smul_comm, smul_mul_assoc, velocity, smul_sub, smul_sub]
    abel
  rw [v]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hz.velocity_tangent hl hr,
    norm_smul_of_nonneg (show 0 ≤ a 0 from norm_nonneg _)]
  change (‖f 0‖ * ‖velocity z l r‖)^2 ≤ _
  simp only [a, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Profile
end KSVacuum
