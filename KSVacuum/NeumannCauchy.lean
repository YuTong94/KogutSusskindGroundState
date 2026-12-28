import KSVacuum.NeumannCurvature

/-!
# Scalar and vector Cauchy–Schwarz estimates for a positive integral
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable {M : Fn I →ₗ[ℝ] ℝ} (h : ∀ f : Fn I, 0 ≤ M (f^2))

include h

theorem cs_sq (f g : Fn I) : M (f*g)^2 ≤ M (f^2)*M (g^2) := by
  have e (a : ℝ) : 0 ≤ M (f^2) * (a*a) + 2*M (f*g) * a + M (g^2) := by
    have r : (a • f + g)^2 = (a*a) • (f^2) + (2*a) • (f*g) + g^2 := by
      ext x
      simp
      ring
    have p := h (a • f + g)
    rw [r, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at p
    linarith
  have d := discrim_le_zero e
  unfold discrim at d
  linarith

theorem cs (f g : Fn I) : |M (f*g)| ≤ √(M (f^2)) * √(M (g^2)) := by
  rw [← Real.sqrt_mul (h f), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (cs_sq h f g)

theorem sq_add (f g : Fn I) : M ((f+g)^2) ≤ 2*M (f^2) + 2*M (g^2) := by
  have e : (f+g)^2 + (f-g)^2 = (f^2+f^2)+(g^2+g^2) := by ring
  have q := congrArg M e
  simp only [map_add] at q
  linarith [h (f-g)]

theorem sq_sub (f g : Fn I) : M ((f-g)^2) ≤ 2*M (f^2) + 2*M (g^2) := by
  simpa only [← sub_eq_add_neg, neg_sq] using sq_add h f (-g)

theorem sum_cs {J : Type} [Fintype J] (a b : J → ℝ) (f g : J → Fn I) :
    |∑ i, a i * b i * M (f i * g i)| ≤
      √(∑ i, a i^2 * M (f i ^ 2)) * √(∑ i, b i^2 * M (g i ^ 2)) := by
  let x := fun i => |a i| * √(M (f i^2))
  let y := fun i => |b i| * √(M (g i^2))
  have e : |∑ i, a i * b i * M (f i * g i)| ≤ ∑ i, x i * y i := by
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (cs h _ _) (by positivity : 0 ≤ |a i| * |b i|))
    unfold x y
    exact le_of_eq (by ring)
  have r := univ.sum_mul_sq_le_sq_mul_sq x y
  simp only [x, y, mul_pow, sq_abs, Real.sq_sqrt (h _)] at r
  apply e.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (h _)),
    Real.sq_sqrt (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (h _))]
  exact r

omit h

theorem smul_sq (M : Fn I →ₗ[ℝ] ℝ) (a : ℝ) (f : Fn I) :
    M ((a • f)^2) = a^2*M (f^2) := by
  rw [smul_pow, map_smul, smul_eq_mul]

theorem weighted_sum_sq [Fintype I] (B : Box I) (U : Fn I) {J : Type} [Fintype J]
    (a : J → ℝ) (f : J → Fn I) :
    B.W U ((∑ i, a i • f i)^2) ≤ (∑ i, a i^2) * ∑ i, B.W U (f i^2) := by
  rw [← map_sum, ← smul_eq_mul, ← map_smul]
  apply B.wmono
  intro x _
  simpa only [sum_apply, smul_apply, pow_apply, smul_eq_mul] using
    univ.sum_mul_sq_le_sq_mul_sq a (fun i => f i x)

end KSVacuum.Neumann
