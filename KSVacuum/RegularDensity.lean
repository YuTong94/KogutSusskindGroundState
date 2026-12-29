import KSVacuum.RegularSubstitution

/-!
# An extended potential and the product ball in the regular image
-/

noncomputable section
open Finset Real MeasureTheory Metric
namespace KSVacuum.Hessian
open Cube.Matrix Matrix Perturbed
open scoped MatrixOrder NNReal

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}
variable {G : Grid I} {R z : ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {A W : (I → ℝ) → ℝ} {S : Set (I → ℝ)}
variable [DecidableEq I] {u : I → ℝ}

def Extends (Q : (I → ℝ) → Mat I) (R : ℝ) (A W : (I → ℝ) → ℝ) :=
  ∀ᵐ w ∂volume.restrict (chart Q '' closedBall 0 R),
    W w = transformed A (chart Q) R w

namespace Family
variable (h : Family G α c M V k R L Q)
include h

theorem local_density (s : Small V α c M k L R)
    (e : ∀ x ∈ closedBall 0 R, E x = E 0 + (∑ i, (chart Q x i)^2)/2)
    (m : MeasurableSet S) (t : S ⊆ closedBall 0 R)
    (l : ∀ᵐ w ∂MeasureTheory.volume.restrict (chart Q '' S),
      W w = transformed A (chart Q) R w) (z : ℝ) :
    ∫ x in S, exp (-E x/z - A x) =
      exp (-E 0/z) * ∫ w in chart Q '' S, Perturbed.weight z W w := by
  conv_lhs => simp only [sub_eq_add_neg,exp_add]
  rw [h.subset_change s e m t (fun x => exp (-A x)) z]
  apply congrArg (exp (-E 0/z) * ·)
  apply integral_congr_ae
  have u := (h.positive_jacobian s).filter_mono (ae_mono (Measure.restrict_mono
    (Set.image_mono (f:=chart Q) t) le_rfl))
  filter_upwards [u,l] with w hw hp
  rw [Perturbed.weight,hp,transformed,sub_sub_eq_add_sub,sub_eq_add_neg,exp_add,exp_add,exp_log hw]

theorem subset_density (s : Small V α c M k L R)
    (e : ∀ x ∈ closedBall 0 R, E x = E 0 + (∑ i, (chart Q x i)^2)/2)
    (m : MeasurableSet S) (t : S ⊆ closedBall 0 R)
    (l : Extends Q R A W) (z : ℝ) :
    ∫ x in S, exp (-E x/z - A x) =
      exp (-E 0/z) * ∫ w in chart Q '' S, Perturbed.weight z W w := by
  have u := Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono
    (Set.image_mono (f:=chart Q) t) le_rfl)) l
  exact h.local_density s e m t u z

theorem contains (s : Small V α c M k L R) (hz : 0 < z)
    (t : S ⊆ closedBall 0 R) (r : closedBall 0 (width b z) ⊆ S)
    (v : 2*rootCost V α c M k*a ≤ b) :
    closedBall 0 (width a z) ⊆ chart Q '' S := by
  intro w hw
  rw [mem_closedBall,dist_zero_right] at hw
  have p := h.center.rootCost_nonneg h.volume k
  have l : 2*rootCost V α c M k*‖w‖ ≤ width b z := by
    apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*rootCost V α c M k)).trans
    rw [width,← mul_assoc,width]
    exact mul_le_mul_of_nonneg_right v (by positivity)
  have m := (r.trans t) (show (2*rootCost V α c M k) • w ∈ closedBall 0 (width b z) by
    rwa [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)])
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at m
  obtain ⟨x,⟨j,u⟩,_⟩ := (h.inverse s).2.1 w m
  have y := (h.inverse s).2.2 x j 0 (mem_closedBall_self h.radius)
  rw [chart_zero,u,sub_zero,sub_zero] at y
  exact ⟨x,r (by rw [mem_closedBall,dist_zero_right]; exact y.trans l),u⟩

end Family

end KSVacuum.Hessian
