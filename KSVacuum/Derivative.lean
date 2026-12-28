import KSVacuum.Regularity
import KSVacuum.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

/-!
# Differentiating the full pin at the identity

A first variation stores the base point, skewness and the analytic
derivative. The scalar denominator has zero first variation there. Angle
coordinates have half the quaternion speed.
-/

noncomputable section
open scoped Quaternion
open Filter Topology NormedSpace
namespace KSVacuum

structure Variation (f : ℝ → ℍ) (a : ℍ) : Prop where
  base : f 0 = 1
  skew : star a = -a
  deriv : HasDerivAt f a 0

namespace Variation

variable {f g : ℝ → ℍ} {a b : ℍ}

theorem one : Variation (fun _ => 1) 0 :=
  ⟨rfl, by simp, hasDerivAt_const _ _⟩

theorem mul (h : Variation f a) (k : Variation g b) :
    Variation (fun t => f t * g t) (a+b) := by
  refine ⟨by simp [h.base, k.base], by rw [star_add, h.skew, k.skew, neg_add], ?_⟩
  simpa only [h.base, k.base, one_mul, mul_one] using h.deriv.fun_mul k.deriv

theorem reverse (h : Variation f a) : Variation (fun t => star (f t)) (-a) := by
  refine ⟨by simp [h.base], by rw [star_neg, h.skew], ?_⟩
  have e := reversal.hasFDerivAt.comp_hasDerivAt 0 h.deriv
  change HasDerivAt (fun t => star (f t)) (star a) 0 at e
  rwa [h.skew] at e

theorem average {ι : Type*} [Fintype ι] [Nonempty ι] {F : ι → ℝ → ℍ} {A : ι → ℍ}
    (h : ∀ i, Variation (F i) (A i)) :
    Variation (fun t => avg fun i => F i t) (avg A) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [(h _).base, avg_const]
  · simp only [avg, Quaternion.star_smul, star_sum, (h _).skew, Finset.sum_neg_distrib, smul_neg]
  · exact (HasDerivAt.fun_sum (fun i _ => (h i).deriv)).fun_const_smul _

theorem radius (h : Variation f a) : HasDerivAt (fun t => ‖f t‖) 0 0 := by
  have e := h.deriv.norm_sq.sqrt (by simp [h.base])
  simpa only [Real.sqrt_sq (norm_nonneg _), h.base, Quaternion.inner_def, one_mul,
    Quaternion.re_star, Quaternion.star_eq_neg.mp h.skew, mul_zero, zero_div] using e

theorem normalize (p : Profile) (h : Variation f a) (s : ℝ → ℍ) :
    Variation (fun t => p.normalize (f t) (s t)) a := by
  have hn : ‖f 0‖ = 1 := by rw [h.base, norm_one]
  refine ⟨(p.normalize_unit hn _).trans h.base, h.skew, ?_⟩
  have e := (h.radius.inv (by rw [hn]; norm_num)).fun_smul h.deriv
  simp only [Pi.inv_apply, hn, inv_one, one_smul, neg_zero, zero_div, zero_smul, add_zero] at e
  apply e.congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt h.deriv.continuousAt.norm
    (by rw [hn]; norm_num : (3:ℝ)/5 < ‖f 0‖)] with t ht
  exact p.normalize_high _ _ ht.le

theorem sq_limit (h : Variation f a) :
    Tendsto (fun t : ℝ => ‖f t - 1‖^2 / t^2) (𝓝[≠] 0) (𝓝 (‖a‖^2)) := by
  have e := h.deriv.tendsto_slope_zero.norm.pow 2
  simpa only [zero_add, h.base, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    div_eq_mul_inv, mul_comm] using e

end Variation

def Varies (U : ℝ → Links) (A : Links) : Prop :=
  ∀ v i, Variation (fun t => U t v i) (A v i)

namespace Varies
variable {U : ℝ → Links} {A : Links} (h : Varies U A)
include h

theorem on_segment (v : Site) (i : Axis) (n : ℕ) :
    Variation (fun t => segment (U t) v i n) (Linear.segment A v i n) := by
  induction n with
  | zero => exact Variation.one
  | succ n ih =>
    simp only [segment, Linear.segment]
    exact ih.mul (h _ _)

theorem on_line (v : Site) (i : Axis) (k : ℤ) :
    Variation (fun t => line (U t) v i k) (Linear.line A v i k) := by
  by_cases hk : 0 ≤ k
  · simp only [line, Linear.line, hk, ↓reduceIte]
    exact h.on_segment _ _ _
  · simp only [line, Linear.line, hk, ↓reduceIte]
    exact (h.on_segment _ _ _).reverse

theorem on_connector (v s : Site) :
    Variation (fun t => connector (U t) v s) (Linear.connector A v s) :=
  (h.on_line _ _ _).mul (h.on_line _ _ _)

theorem on_detour (v : Site) (i : Axis) (k : ℤ) (s : Site) :
    Variation (fun t => detour (U t) v i k s) (Linear.detour A v i k s) := by
  rw [Linear.detour, sub_eq_add_neg]
  exact ((h.on_connector _ _).mul (h.on_line _ _ _)).mul (h.on_connector _ _).reverse

theorem on_block {N K : ℕ} (s : Grid N K) (p : Profile) :
    Varies (fun t => s.block p (U t)) (Linear.block s A) := by
  have : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  intro v i
  have e : Variation (fun t => s.mean (U t) v i) (Linear.block s A v i) := by
    apply Variation.average (F := fun r : Sample s.pitch => fun t =>
      detour (U t) (s.anchor v) i (s.span v i) (offset r))
    exact fun _ => h.on_detour _ _ _ _
  exact e.normalize p (fun t => s.straight (U t) v i)

theorem on_plan {N M : ℕ} (r : Plan N M) (p : Profile) :
    Varies (fun t => r.reduce p (U t)) (Linear.reduce r A) := by
  induction r generalizing U A with
  | done => exact h
  | step s tail ih => exact ih (h.on_block s p)

theorem on_period {N M : ℕ} (r : Plan N M) (p : Profile) (i : Axis) :
    Variation (fun t => r.period p (U t) i) (Linear.B r A i) :=
  (h.on_plan r p).on_segment _ _ _

end Varies

def Angular (A : Links) : Prop := ∀ v i, (A v i).re = 0

/-- Angular parametrization with generators of quaternion norm 1/2. -/
def expLinks (A : Links) (t : ℝ) : Links :=
  fun v i => exp (t • ((1/2 : ℝ) • A v i))

theorem expLinks_unitary {A : Links} (h : Angular A) (t : ℝ) : Unitary (expLinks A t) := by
  intro v i
  simp [expLinks, Quaternion.norm_exp, h v i]

theorem expLinks_varies {A : Links} (h : Angular A) : Varies (expLinks A) ((1/2 : ℝ) • A) := by
  intro v i
  refine ⟨by simp [expLinks], ?_, ?_⟩
  · simp only [Pi.smul_apply, Quaternion.star_smul, Quaternion.star_eq_neg.mpr (h v i), smul_neg]
  · simpa [expLinks] using hasDerivAt_exp_smul_const ((1/2 : ℝ) • A v i) (0 : ℝ)

theorem period_derivative {N M : ℕ} (r : Plan N M) (p : Profile)
    {A : Links} (h : Angular A) (i : Axis) :
    HasDerivAt (fun t => r.period p (expLinks A t) i) ((1/2 : ℝ) • Linear.B r A i) 0 := by
  rw [← Linear.B_smul]
  exact ((expLinks_varies h).on_period r p i).deriv

theorem pin_quadratic_limit {N M : ℕ} (r : Plan N M) (p : Profile)
    {A : Links} (h : Angular A) :
    Tendsto (fun t : ℝ => r.pin p (expLinks A t) / t^2) (𝓝[≠] 0)
      (𝓝 ((1/2 : ℝ) * (‖Linear.B r A .x‖^2 + ‖Linear.B r A .y‖^2))) := by
  have e (i : Axis) := ((expLinks_varies h).on_period r p i).sq_limit
  have k := ((e .x).add (e .y)).const_mul 2
  simp only [Linear.B_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
    ← add_div, ← mul_div_assoc] at k
  unfold Plan.pin
  convert k using 2
  ring

end KSVacuum
