import KSVacuum.CoverKernelBinding
import KSVacuum.CoverKernelStencils
import KSVacuum.RectJetRooted

/-!
# Summable local jets before periodization of the lifted physical action
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Physical
open KSVacuum.Haar KSVacuum.Haar.Forest KSVacuum.Haar.Forest.Rect
open TreeChart TreeChart.Series
open KSVacuum.Uneven.Slab.Elliptic.Exhaustion
open Energy (Lattice)
open Sheets
variable {N M T k d r : ℕ} {α C D R : ℝ}

variable {L : Link → Type} (v : Energy.Lattice) (s : Slots d)

variable [∀ e, Fintype (L e)]

theorem crop_norm
    (x : Site) (r : ℕ) (e : Link) : ‖crop L x r e‖ ≤ 1 := by
  apply (crop L x r e).opNorm_le_bound zero_le_one
  intro v
  rw [one_mul]
  by_cases h : Rect.Near r x e.1
  · rw [crop,dite_eq_left h]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
      norm_le_pi_norm v (⟨⟨e,h⟩,a⟩ : Inputs L x r)
  rw [crop,dite_eq_right h]
  change ‖(0 : L e → ℝ)‖ ≤ ‖v‖
  rw [norm_zero]
  exact norm_nonneg _

variable {W : ∀ e, (L e → ℝ) → GroupQ} {P : Coefficient d} {n : ℕ}
    (h : ∀ e, Jets.Link n (W e) D) (b : Jets.LogBound n C)
    (p : 0 < α) (w : Controlled P α R)
include h

theorem read_link (x : Site) (r : ℕ) (e : Link) :
    Jets.Link n (fun y => read W x r y e) D :=
  Jets.Control.pull (h e) (crop L x r e) (crop_norm (L:=L) x r e)

include b p
theorem local_bound (P : Coefficient d) (u : Unit) (j : ℕ) (u₀ : j ≤ n)
    (y : Args L v s → ℝ) :
    ‖iteratedFDeriv ℝ j (localTerm W P v s u) y‖ ≤
      Jets.price n d j C D α * (Series.weight α v s * |P v s|) :=
  Jets.derivative_bound (read_link h (project 0 0 0 v) (reach v s)) v s b p P j u₀ y

include w
theorem local_stencils :
    Stencils n (localTerm W P v)
      (fun j s _ => Jets.envelope P v n C D α j s) := by
  refine ⟨fun s _ => ?_,fun j _ => ?_,fun j u s i => local_bound v s h b p P i j u⟩
  · exact ((Jets.monomial_control (read_link h (project 0 0 0 v) (reach v s))
      v s b).left (P v s)).smooth
  simp only [Fintype.sum_unique]
  exact (w v).1.mul_left _

end Physical

end KSVacuum.Hessian.Cover
