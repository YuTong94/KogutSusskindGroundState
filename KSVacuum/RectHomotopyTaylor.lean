import KSVacuum.RectHomotopyCost
import KSVacuum.VarianceSymmetryCost

/-!
# The eleventh-order Taylor estimate for the actual classical parent value
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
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
open Real
open Jets
variable {ε C C₀ D₀ : ℝ}

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
open MinimumPath
open Linearized
variable (Z : Edge n m l → Color) (h : ℝ)
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
  (hs : σ ∈ Set.Ioo (0:ℝ) 1)
open Perturbed.Variance.Roots
variable {τ H₀ : ℝ} {F : Coefficient r} (hF : Controlled F τ H₀) (hp : 0 < τ)

attribute [local irreducible] graphPrice pathPrice jointPrice
variable (withinChart : ‖X₀‖ < chartRadius w α A γ J B)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
variable (z₀ : Energy.Lattice) (L₀ : ℕ)
attribute [local irreducible] childPrice parentPrice higherPrice

include s₀ p lγ cells bB size t q₁ q₂ grid hc

theorem classical_cost :
    ∀ Z, ‖Z‖ < chartRadius w α A γ J B →
      Costed (parentPrice w α A γ J B) Z (P.orderChart w α A γ J B D G 0 z₀) := by
  intro Z h
  exact P.parent_cost (TreeChart.project n m l z₀) 1 w s₀ p lγ t q₁ q₂ grid hc cells bB
    (trivial n m l) size (half_pos (curvatureLimit_pos bB w α A γ J)).le h

theorem classical_taylor (u : ‖boxAngles n m l z₀ L₀ V‖ < chartRadius w α A γ J B) :
    |P.orderChart w α A γ J B D G 0 z₀ (boxAngles n m l z₀ L₀ V) -
      P.parentTaylor w α A γ J B D G L₀ 0 z₀ V| ≤
      parentPrice w α A γ J B 11 * ‖boxAngles n m l z₀ L₀ V‖^11 / (Nat.factorial 11:ℝ) :=
  P.parentTaylor_costed V w L₀ 0 z₀ (by decide)
    (P.classical_cost w s₀ p lγ t q₁ q₂ grid hc cells bB size z₀) u

end KSVacuum.Haar.Forest.Rect.Mesh
