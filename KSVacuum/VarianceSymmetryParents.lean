import KSVacuum.VarianceSymmetryLinear
import KSVacuum.VarianceSymmetryBulk
import KSVacuum.RectVariationParents

/-!
# The linear parent coefficient vanishes at identity for every locally gauge-invariant root
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
section
variable {n m l : ℕ}

theorem simultaneous_shift (h : GroupQ) (X : Edge n m l → Color) :
    shiftedParent 1 (simultaneous h X) =
      changeFrame (shiftedParent 1 X) (fun _ => h⁻¹) := by
  funext e
  simp only [shiftedParent,simultaneous_apply,turn_rotate,Pi.one_apply,mul_one,
    changeFrame,inv_inv]

variable [NeZero n] [NeZero m] [NeZero l] {δ : ℝ}

theorem identity_curvature_germ (p : 0 < δ) :
    ∀ᶠ X : Edge n m l → Color in 𝓝 0, Curvature (shiftedParent 1 X) δ := by
  filter_upwards [closedBall_mem_nhds (0 : Edge n m l → Color)
    (div_pos p (show 0 < (12 : ℝ) by norm_num))] with X hx
  rw [mem_closedBall,dist_zero_right] at hx
  refine (nearby_curvature (trivial n m l) (show 0 ≤ 3*‖X‖ by positivity)
    (shifted_dist (X := X))).mono ?_
  linarith

theorem gauge_fderiv_zero (F : (Edge n m l → GroupQ) → ℝ) (p : 0 < δ)
    (e : ∀ H V, Curvature V δ → F V = F (changeFrame V H)) :
    fderiv ℝ (fun X => F (shiftedParent 1 X)) 0 = 0 := by
  apply invariant_fderiv_zero
  intro h
  filter_upwards [identity_curvature_germ p] with X hx
  rw [Function.comp_apply,simultaneous_shift]
  exact (e _ _ hx).symm

end

open Atlas StarBlock Atlas.ArrayChart
open TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
open Perturbed.Variance
variable {k n m l N M T : ℕ}
variable (P : Mesh k N M T n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (w : Window k)
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (lγ : 0 < γ) (t : ClassicalSymmetry G) (s₁ : LowerSymmetry G)
variable {B β : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ)
  (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size

theorem bulk_linear_zero (z : ℝ) :
    fderiv ℝ (fun X => polynomial
      (P.bulkInputs w α A γ J B D G (shiftedParent 1 X)) z) 0 = 0 := by
  apply gauge_fderiv_zero (fun W => polynomial (P.bulkInputs w α A γ J B D G W) z)
    (curvatureLimit_pos bB w α A γ J)
  exact fun H W b => P.bulk_polynomial_frame H W w s₀ p lγ t s₁
    q₁ q₂ grid hc cells bB b size le_rfl z

end KSVacuum.Haar.Forest.Rect.Mesh
