import KSVacuum.ScaledFamily

/-!
# Uniform lower bound in the fixed graph norm
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

def lowerConstant (B : ℝ) := 1+5*compareCost B*inverseBound B*(compareCost B+1)

theorem inverse_nonneg (B : ℝ) : 0 ≤ inverseBound B := by
  have := C_nonneg B
  unfold inverseBound
  positivity

theorem lower_ge (B : ℝ) : 1 ≤ lowerConstant B := by
  have := inverse_nonneg B
  have e : 0 ≤ compareCost B := by linarith [compare_ge B]
  unfold lowerConstant
  exact le_add_of_nonneg_right (by positivity)

include h p' a in
theorem pre_lower (v : System N m) :
    graph k c v ≤ lowerConstant B * graph k c (pre g f D c t N m v) := by
  let u := pre g f D c t N m v
  have p : 0 ≤ compareCost B := by linarith [compare_ge B]
  have e : saddle g f D c t N m (v.1,v.2.1,v.2.2) = (mainGram k c N u.1,u.2.1,u.2.2) :=
    (pre_eq v).symm
  have r : size k D c t v ≤ inverseBound B *
      (compareCost B * size k 0 c 1 u + ‖u.2.1‖ + ‖u.2.2‖) :=
    solution_bound h p' a (mul_nonneg p (size_nonneg _)) (reference_dual a u) e
  have s : compareCost B * size k 0 c 1 u + ‖u.2.1‖ + ‖u.2.2‖ ≤
      (compareCost B+1) * (5*graph k c u) := by
    have l : ‖u.2.1‖ + ‖u.2.2‖ ≤ size k 0 c 1 u := by
      unfold size
      linarith only [W_pos (k := k) (D := 0) (c := c) (t := 1) u.1]
    linarith only [l,mul_le_mul_of_nonneg_left (size_le (k := k) (c := c) u)
      (show 0 ≤ compareCost B + 1 by positivity)]
  have z := (graph_compare (k := k) a v).trans (mul_le_mul_of_nonneg_left
    (r.trans (mul_le_mul_of_nonneg_left s (inverse_nonneg B))) p)
  change graph k c v ≤ lowerConstant B * graph k c u
  unfold lowerConstant
  linarith only [z,graph_nonneg (k := k) (c := c) u]

def stepSize (B : ℝ) := (upperConstant B^2)⁻¹
def rate (B : ℝ) := √(1-stepSize B / lowerConstant B^2)

theorem step_size (B : ℝ) : stepSize B ∈ Set.Ioc (0:ℝ) 1 := by
  have h := upper_ge B
  unfold stepSize
  exact ⟨inv_pos.mpr (by nlinarith),inv_le_one_of_one_le₀ (by nlinarith)⟩

theorem rate_sq (B : ℝ) : rate B ^ 2 = 1-stepSize B / lowerConstant B^2 := by
  have p := lower_ge B
  have q := (step_size B).2
  exact Real.sq_sqrt (sub_nonneg.mpr ((div_le_one (by nlinarith)).mpr (by nlinarith)))

theorem rate_range (B : ℝ) : rate B ∈ Set.Ico (0:ℝ) 1 := by
  have l := lower_ge B
  have q := div_pos (step_size B).1 (show 0 < lowerConstant B^2 by nlinarith)
  exact ⟨sqrt_nonneg _,by nlinarith only [rate_sq B,q]⟩

end KSVacuum.Uneven.Slab
