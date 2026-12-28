import KSVacuum.JointLaw

/-!
# Coherent amplitudes and a separate failure flag
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Initialization.Law

variable {α : Type} [Fintype α]

def amp (p : Law α) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun a => (√(p.mass a) : ℂ)

def kept (p : Law α) (P : α → Prop) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun a => if P a then (√(p.mass a) : ℂ) else 0

def lost (p : Law α) (P : α → Prop) := p.test fun a => if P a then 0 else 1

theorem amp_norm (p : Law α) : ‖p.amp‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,one_pow,← p.total]
  apply sum_congr rfl
  intro i _
  simp [amp,sq_sqrt (p.pos i)]

theorem kept_norm (p : Law α) (P : α → Prop) : ‖p.kept P‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [EuclideanSpace.norm_sq_eq,one_pow,← p.total]
  apply sum_le_sum
  intro i _
  by_cases hi : P i
  · simp [kept,hi,sq_sqrt (p.pos i)]
  · simp [kept,hi,p.pos i]

theorem sqrt_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a-√b)^2 ≤ |a-b| := by
  rcases le_total a b with k | k
  · rw [abs_of_nonpos (sub_nonpos.mpr k)]
    nlinarith [sq_sqrt ha,sq_sqrt hb,
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt k) (sqrt_nonneg a)]
  rw [abs_of_nonneg (sub_nonneg.mpr k)]
  nlinarith [sq_sqrt ha,sq_sqrt hb,
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt k) (sqrt_nonneg b)]

theorem vector_error (p q : Law α) (P : α → Prop) {δ : ℝ}
    (h : ∀ f : α → ℝ, (∀ i, |f i| ≤ 1) → (∀ i, ¬ P i → f i = 0) →
      |p.test f - q.test f| ≤ δ) :
    ‖p.kept P - q.amp‖^2 ≤ δ + q.lost P := by
  let f : α → ℝ := fun i => if P i then (if q.mass i ≤ p.mass i then 1 else -1) else 0
  have k := (le_abs_self _).trans (h f (by intro i; unfold f; split_ifs <;> norm_num)
    (by intro i hi; simp [f,hi]))
  refine le_trans ?_ (add_le_add_left k _)
  rw [EuclideanSpace.norm_sq_eq,lost,test,test,test,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : P i
  · simp only [PiLp.sub_apply,kept,amp,ite_eq_left hi,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,f,mul_zero,add_zero]
    apply (sqrt_cost (p.pos i) (q.pos i)).trans_eq
    split
    · rw [abs_of_nonneg (sub_nonneg.mpr (by assumption))]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (by assumption)))]
      ring
  · simp [kept,amp,hi,f,sq_sqrt (q.pos i)]

end KSVacuum.Initialization.Law
