import KSVacuum.FreeCoordinate

/-!
# All finite absolute moments at the natural scale after conditioning
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

theorem power (hz : 0 < z) (u : ℝ) (p : ℕ) :
    |u|^p ≤ p.factorial * (√z)^p * exp (|u| * √z/z) := by
  have m := sqrt_pos_of_pos hz
  have d : |u| * √z/z = |u|/√z := by
    rw [div_eq_div_iff hz.ne' m.ne',mul_assoc,← sq,sq_sqrt hz.le]
  have e := pow_div_factorial_le_exp (|u|/√z) (by positivity) p
  rw [div_pow] at e
  rw [d]
  have b : (0:ℝ) < p.factorial := by positivity
  field_simp at e
  linarith

theorem Free.moments (g : Free i S) (h : Potential L V)
    (hz : 0 < z) (hu : z ≤ 1) (p : ℕ) :
    let f := S.indicator (weight z V)
    Integrable (fun x => f x * |x i|^p) ∧
      (∫ x, f x * |x i|^p) ≤ 2*p.factorial*exp (1/2+L)*(√z)^p * ∫ x, f x := by
  intro f
  obtain ⟨m,n⟩ := g.exponential h hz (sqrt_nonneg z)
  let C := (p.factorial:ℝ)*(√z)^p
  have b := m.const_mul C
  have q (x : I → ℝ) : 0 ≤ f x := Set.indicator_nonneg (fun y _ => (weight_pos z V y).le) x
  have k (x : I → ℝ) : f x * |x i|^p ≤ C*(f x * exp (|x i| * √z/z)) :=
    (mul_le_mul_of_nonneg_left (power hz (x i) p) (q x)).trans_eq (mul_left_comm ..)
  have mf : Integrable f := (h.integrable hz).indicator g.measurable
  have w : Integrable (fun x => f x * |x i|^p) := by
    apply b.mono' (mf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    filter_upwards with x
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (q _) (pow_nonneg (abs_nonneg _) p))]
    exact k x
  refine ⟨w,(integral_mono w b k).trans ?_⟩
  rw [integral_const_mul]
  have l : charge z L (√z) ≤ exp (1/2+L) := by
    rw [charge,exp_le_exp,sq_sqrt hz.le,show z/(2*z)=1/2 by field_simp]
    exact add_le_add le_rfl (mul_le_of_le_one_right h.pos (sqrt_le_one.mpr hu))
  apply (mul_le_mul_of_nonneg_left n (show 0 ≤ C by unfold C; positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg q)
  unfold C
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ (p.factorial:ℝ)*(√z)^p)).trans_eq (by ring)

end KSVacuum.Perturbed
