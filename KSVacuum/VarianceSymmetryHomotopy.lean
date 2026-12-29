import KSVacuum.VarianceSymmetryParents
import KSVacuum.RectHomotopyCells

/-!
# Gauge invariance along the entire homotopy and at each classical child and parent root
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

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
include s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small

theorem saddleField_frame (σ : ℝ) (hσ : |σ| ≤ 1) :
    P.saddleField w α A γ J B D G σ (changeFrame V H) =
      changeFrame (P.saddleField w α A γ J B D G σ V) (P.rootFrame H) :=
  P.fields_covariant H V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size small

theorem pathRoot_frame (x : Vert N M T) (σ : ℝ) (hσ : |σ| ≤ 1) :
    P.pathRoot w α A γ J B D G V x σ =
      P.pathRoot w α A γ J B D G (changeFrame V H) x σ := by
  unfold pathRoot higherAt
  refine sum_congr rfl fun i hi => ?_
  change evaluate (G 0 i) (root x) (P.saddleField w α A γ J B D G σ V) =
    evaluate (G 0 i) (root x) (P.saddleField w α A γ J B D G σ (changeFrame V H))
  rw [P.saddleField_frame H V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small σ hσ]
  have a := mem_Icc.mp hi
  exact (evaluate_frame (s₀ 0 i (by unfold Local.Listed; omega) (by simp; omega))
    p _ _ _ (t i hi)).symm

theorem childValue_frame (x : Vert N M T) :
    P.childValue w α A γ J B D G V x =
      P.childValue w α A γ J B D G (changeFrame V H) x := by
  unfold childValue
  refine congrArg₂ (fun a b : ℝ => a+b) ?_ ?_
  · rw [P.saddleField_frame H V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small 0 (by simp),
      ← tensor_evaluates (root x) cells lγ,← tensor_evaluates (root x) cells lγ]
    exact (evaluate_frame (tensor_bound cells lγ) lγ _ _ _ (tensor_isotropic D)).symm
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro σ hσ
  exact P.pathRoot_frame H V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small x σ
    ((abs_of_nonneg hσ.1).le.trans hσ.2)

theorem parentValue_frame (v : Vert n m l) :
    P.parentValue w α A γ J B D G V v =
      P.parentValue w α A γ J B D G (changeFrame V H) v :=
  sum_congr rfl fun x _ => P.childValue_frame H V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small x

omit b₀ small in
theorem childValue_linear_zero (x : Vert N M T) :
    fderiv ℝ (fun X => P.childValue w α A γ J B D G (shiftedParent 1 X) x) 0 = 0 :=
  gauge_fderiv_zero (fun W => P.childValue w α A γ J B D G W x)
    (curvatureLimit_pos bB w α A γ J)
    (fun H W b => P.childValue_frame H W w s₀ p lγ t q₁ q₂ grid hc cells bB b size le_rfl x)

omit b₀ small in
theorem parentValue_linear_zero (v : Vert n m l) :
    fderiv ℝ (fun X => P.parentValue w α A γ J B D G (shiftedParent 1 X) v) 0 = 0 :=
  gauge_fderiv_zero (fun W => P.parentValue w α A γ J B D G W v)
    (curvatureLimit_pos bB w α A γ J)
    (fun H W b => P.parentValue_frame H W w s₀ p lγ t q₁ q₂ grid hc cells bB b size le_rfl v)

end KSVacuum.Haar.Forest.Rect.Mesh
