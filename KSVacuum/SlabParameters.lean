import KSVacuum.SlabEuclidean

/-!
# Dependence on time frequency and aspect ratio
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


structure Parameters (D : ℂ) (c t B : ℝ) : Prop where
  length : 0 < c
  cosine : t ∈ Set.Icc (-1:ℝ) 1
  aspect : scale c ≤ B
  phase : ‖D‖ ≤ 2

def timePhase (τ : ℝ) := Complex.exp ((τ:ℂ)*Complex.I) - 1

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

theorem parameters (hc : 0 < c) (h : scale c ≤ B) (τ : ℝ) :
    Parameters (timePhase τ) c (cos τ) B := by
  refine ⟨hc,⟨neg_one_le_cos _,cos_le_one _⟩,h,?_⟩
  exact (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I,norm_one]; norm_num)

theorem compact_parameters {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h : c ∈ Set.Icc c₀ c₁) (τ : ℝ) :
    Parameters (timePhase τ) c (cos τ) (3/c₀+c₁) :=
  parameters (h₀.trans_le h.1) (add_le_add
    (div_le_div_of_nonneg_left (by norm_num) h₀ h.1) h.2) τ

include a in
theorem Parameters.positive : 0 < B := (scale_pos a.length).trans_le a.aspect

def H (B : ℝ) := √(3*(5+4*B)*liftCost)
def K (B : ℝ) := √((2+18*liftCost)*30000*B)

theorem H_nonneg (B : ℝ) : 0 ≤ H B := sqrt_nonneg _
theorem K_nonneg (B : ℝ) : 0 ≤ K B := sqrt_nonneg _

include a in
theorem Parameters.H_sq : H B ^ 2 = 3*(5+4*B)*liftCost :=
  Real.sq_sqrt (by have := liftCost_pos; have := a.positive; positivity)

include a in
theorem Parameters.K_sq : K B ^ 2 = (2+18*liftCost)*30000*B :=
  Real.sq_sqrt (by have := liftCost_pos; have := a.positive; positivity)

def W (k : ℕ) (D : ℂ) (c t : ℝ) (Y : Fields N) :=
  ‖Y‖ + ‖A k D c t N Y‖ + ‖adjoint (G k D N) Y‖

theorem W_pos (Y : Fields N) : 0 ≤ W k D c t Y := by unfold W; positivity

theorem W_add (U V : Fields N) : W k D c t (U+V) ≤ W k D c t U + W k D c t V := by
  unfold W
  rw [map_add,map_add]
  linarith only [norm_add_le U V,norm_add_le (A k D c t N U) (A k D c t N V),
    norm_add_le (adjoint (G k D N) U) (adjoint (G k D N) V)]

end KSVacuum.Uneven.Slab
