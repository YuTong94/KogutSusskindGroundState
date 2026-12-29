import KSVacuum.VarianceMeasure

/-!
# Cancellation of the Gaussian coordinate against an ordinary derivative
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

theorem plain_parts [DecidableEq I] (hz : 0 < z) (hu : z ≤ 1)
    (d : Direction i f g) (a : Continuous f) (b : Continuous g)
    {C : ℝ} (q : ∀ x, |f x| ≤ C) (r : ∀ x, |g x| ≤ D) :
    integral z (fun x => x i * f x) = z*integral z g := by
  let O := fun _ : I → ℝ => (0 : ℝ)
  have n : Direction i O O := fun _ _ => hasDerivAt_const _ _
  have e (A : (I → ℝ) → ℝ) : evaluated z O A 0 = fun x => A x * density z x := by
    funext x
    simp only [evaluated,zero_mul,density]
  have u := integration_by_parts (v := 0) d n a b continuous_const continuous_const hz
    (by rw [e]; exact bounded_int hz a q) (by rw [e]; exact bounded_int hz b r)
    (by rw [e]; exact product_int hz hu i a q)
    (by rw [e]; simp [O])
  rw [mul_zero,zero_mul,sub_zero,expectation,expectation,← mul_div_assoc] at u
  have p := mass_pos (V := O) continuous_const (B := 0) (fun _ => (abs_zero.le)) hz 0
  have l := (div_left_inj₀ p.ne').mp u
  rw [moment,moment,e,e] at l
  exact l

theorem Regular.sampled_direction [DecidableEq I] (a : Regular p f) (i : I) (s : ℝ) :
    Direction i (fun x => f (s • x)) (fun x => s*grad i f (s • x)) := by
  intro x t
  have q := (a.direction i (s • x) (s*t)).comp t ((hasDerivAt_id' t).const_mul s)
  have e (t : ℝ) : s • (x + Pi.single i t) = s • x + Pi.single i (s*t) := by
    ext j
    simp [Pi.single_apply,mul_add]
  simp_rw [e]
  simpa only [Function.comp_def,mul_one,mul_comm (grad _ _ _)] using q

end KSVacuum.Perturbed.Variance
