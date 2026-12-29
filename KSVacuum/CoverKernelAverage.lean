import KSVacuum.CoverKernelPencil
import KSVacuum.CoverKernelIntegral

/-!
# Periodization commutes with averaging a uniformly summable family
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open MeasureTheory

variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {K : ℝ → X → X → ℝ}

def integrate (K : ℝ → X → X → ℝ) (x y : X) := ∫ t in (0:ℝ)..1, K t x y

structure Uniform (G : Grid X) (α C : ℝ) (K : ℝ → X → X → ℝ) : Prop where
  rows : ∀ t ∈ Set.Icc (0:ℝ) 1, Rows G α C (K t)
  integrable : ∀ x y, IntervalIntegrable (fun t => K t x y) volume 0 1

namespace Uniform
variable (v : Uniform G α C K)
include v

theorem averaged : Rows G α C (integrate K) := by
  have u := v.rows 0 (Set.left_mem_Icc.mpr zero_le_one)
  refine ⟨u.rate,u.pos,fun x => ?_⟩
  have k := Mass.mean (F := fun t => charged G α (K t) x)
    (fun t ht => (v.rows t ht).total x)
    (fun y => (v.integrable x y).abs.const_mul (exp (α*G.d x y)))
  apply k.mono (fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _))
  intro y
  simp only [charged,integrate,mean,intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs zero_le_one)
    (exp_pos _).le

variable [Countable X] [DecidableEq I] (q : Period X I)

theorem row_integral (x : X) (j : I) :
    q.row (integrate K) x j = ∫ t in (0:ℝ)..1, q.row (K t) x j := by
  let f (t : ℝ) (y : X) := if q.project y = j then K t x y else 0
  have b (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : Mass (fun y => |f t y|) C := by
    apply ((v.rows t ht).plain x).mono (fun _ => abs_nonneg _)
    intro y
    by_cases h : q.project y = j
    · simp [f,h]
    simp [f,h]
  have l (y : X) : IntervalIntegrable (fun t => f t y) volume 0 1 := by
    by_cases h : q.project y = j
    · simpa only [f,h,ite_true] using v.integrable x y
    simp [f,h]
  change q.row (integrate K) x j = ∫ t in (0:ℝ)..1, ∑' y, f t y
  rw [← mean_tsum (F := f) b l,Period.row]
  refine tsum_congr fun y => ?_
  by_cases h : q.project y = j <;> simp [mean,integrate,f,h]

theorem matrix_integral (i j : I) :
    q.matrix (integrate K) i j = ∫ t in (0:ℝ)..1, q.matrix (K t) i j :=
  v.row_integral q _ _

theorem compatible_integral (h : ∀ t ∈ Set.Icc (0:ℝ) 1, q.Compatible (K t)) :
    q.Compatible (integrate K) := by
  intro x j
  rw [v.row_integral q,v.matrix_integral q]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  exact fun t ht => h t ht x j

end Uniform

end KSVacuum.Hessian.Cover
