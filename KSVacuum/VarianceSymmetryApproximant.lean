import KSVacuum.VarianceSymmetryParents
import KSVacuum.RectBulkPolynomial

/-!
# Full gauge invariance and vanishing linear parent coefficient of the finite bulk approximant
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

theorem leading_frame :
    P.leadingValue w α A γ J B D G V =
      P.leadingValue w α A γ J B D G (changeFrame V H) := by
  simp only [leadingValue,saddle,classical,Function.comp_apply,fiberEnergy]
  have e := P.fields_covariant H V w s₀ p lγ t (σ := 1) (by simp)
    q₁ q₂ grid hc cells bB b₀ size small
  simp only [classical] at e
  rw [e,classical_frame _ _ s₀ p t cells lγ]

include s₁

theorem bulkCoefficient_frame (j : ℕ) :
    P.bulkCoefficient w α A γ J B D G V j =
      P.bulkCoefficient w α A γ J B D G (changeFrame V H) j := by
  refine sum_congr rfl fun s _ => ?_
  simpa only [Function.comp_apply,map_zero] using
    (P.bulk_coeff_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small s (j-s)).eq_of_nhds

theorem cubicValue_frame (z : ℝ) :
    P.cubicValue w α A γ J B D G V z =
      P.cubicValue w α A γ J B D G (changeFrame V H) z := by
  rw [← P.polynomial_value V w,← P.polynomial_value (changeFrame V H) w]
  exact P.bulk_polynomial_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small z

theorem approximant_frame (z : ℝ) :
    P.approximant w α A γ J B D G V z =
      P.approximant w α A γ J B D G (changeFrame V H) z := by
  rw [approximant,approximant,
    P.leading_frame H V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small,
    P.cubicValue_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small]

omit b₀ small in
theorem bulkCoefficient_linear_zero (j : ℕ) :
    fderiv ℝ (fun X => P.bulkCoefficient w α A γ J B D G (shiftedParent 1 X) j) 0 = 0 :=
  gauge_fderiv_zero (fun W => P.bulkCoefficient w α A γ J B D G W j)
    (curvatureLimit_pos bB w α A γ J)
    (fun H W b => P.bulkCoefficient_frame H W w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b size le_rfl j)

omit b₀ small in
theorem approximant_linear_zero (z : ℝ) :
    fderiv ℝ (fun X => P.approximant w α A γ J B D G (shiftedParent 1 X) z) 0 = 0 :=
  gauge_fderiv_zero (fun W => P.approximant w α A γ J B D G W z)
    (curvatureLimit_pos bB w α A γ J)
    (fun H W b => P.approximant_frame H W w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b size le_rfl z)

end KSVacuum.Haar.Forest.Rect.Mesh
