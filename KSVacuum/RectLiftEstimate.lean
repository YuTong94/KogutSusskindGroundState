import KSVacuum.RectLiftAngles

/-!
# Interior-margin reduction to a linear response bound on the positive cell minimizers
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (hσ : |σ| ≤ 1) {L R ε : ℝ}
  (T₀ : P.Scalar → Vert n m l → GroupQ) (e₀ : 0 ≤ ε)
variable {B β z E : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
variable {X₀ : Edge n m l → Color}
variable (strict : δ < curvatureLimit w α A γ J B)
variable (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
open Linearized
open Jets
variable (f₀ : Edge N M T) (X₁ : Edge n m l → Color)
variable (a b' : Fin 3) (d₀ : Edge N M T)
variable {V₀ V₁ : Edge n m l → GroupQ} {u₀ u₁ : P.Scalar → ℝ} {S : ℕ}
variable (fit : FitsWindow n m l (S+10))
  (inside : 2*((S:ℝ)+10)*δ ≤ cutRadius w α A γ J B)

def curlRate (k : ℕ) (E : ℝ) := E * (1 + Real.log k) / (k:ℝ)^2

/-- A purely linear estimate. It contains no chart, nonlinear potential or stationary branch. -/
def LinearEstimate (D : Responses g f c) (E : ℝ) : Prop :=
  ∀ (x : Vert N M T) (i j : Fin 3) (δ : ℝ) (X : Edge n m l → Color)
      (Z : Edge N M T → ℍ),
    0 ≤ δ → Mild (P.parentCell x) δ X → (∀ e, (Z e).re = 0) →
    Linearized.read P Z = imaginary X →
    (∀ Y, (∀ e, (Y e : ℍ).re = 0) → Linearized.read P Y = imaginary X →
      leading D Z ≤ leading D Y) →
    ‖curl x i j Z‖ ≤ curlRate k E * δ

def liftBill (w : Window k) (α A γ J B : ℝ) := 2 * liftError w α A γ J B * (Rect.logCost*2)^2

theorem liftBill_nonneg (w : Window k) (α A γ J B : ℝ) :
    0 ≤ liftBill w α A γ J B :=
  mul_nonneg (mul_nonneg zero_le_two (liftError_nonneg ..)) (sq_nonneg _)

variable (lin : P.LinearEstimate D E)
include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ lin

theorem curl_estimate (e : 0 ≤ δ) (h : Mild (P.parentCell x) δ X₁) :
    ‖curl x a b' (P.linearLift w α A γ J B D G σ X₁)‖ ≤ curlRate k E * δ := by
  have d := P.stationary_tangent w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size (exponential_tangent X₁)
  rw [colourField_imaginary] at d
  exact lin x a b' _ X₁ _ e h d.real_zero
    (P.linearLift_constraint w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size X₁)
    (fun _ => P.linearLift_minimum w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size X₁)

include fit inside b₀ sδ in
theorem stationary_margin :
    Folding.face (P.saddleField w α A γ J B D G σ V) x a b' ≤
      curlRate k E * δ + liftBill w α A γ J B * (((S:ℝ)+10)*δ)^2 +
        faceLoss w α A γ J B * Real.exp (-influenceRate w α A γ J B*S) := by
  obtain ⟨u,y₀,u₀,u₁⟩ := clipped_chart (P.parentCell x) V w b₀ fit inside
  apply (P.cut_estimate x V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size sδ a b' u).trans
  apply add_le_add_left
  have f₀ := P.face_remainder x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size u₁ a b'
  rw [y₀] at f₀
  apply f₀.trans
  refine add_le_add (P.curl_estimate x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size _ a b' lin b₀.nonneg
    (clipped_mild (P.parentCell x) V b₀ fit)) ?_
  have z₀ := liftError_nonneg w α A γ J B
  have z₁ := (norm_nonneg _).trans u₀
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left u₀ z₀) u₀ (norm_nonneg _) (mul_nonneg z₀ z₁))
    zero_le_two).trans_eq
  unfold liftBill
  ring

end KSVacuum.Haar.Forest.Rect.Mesh
