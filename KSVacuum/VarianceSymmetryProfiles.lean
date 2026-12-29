import KSVacuum.VarianceSymmetryExterior
import KSVacuum.RectHomotopyTaylor
import KSVacuum.VarianceRootTransfer

/-!
# Combining the classical derivative budget and four positive-order profiles without changing their roots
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
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable (L j r : ℕ) (v : Energy.Lattice)
open Perturbed.Variance.Roots
variable {K : ℕ → ℝ} {μ₀ μ₁ C₀ C₁ : ℝ}
  (p₀ : 0 < μ₀) (p₁ : 0 < μ₁)
  (base : ExteriorAt (P.parentValue w α A γ J B D G) (curvatureLimit w α A γ J B/2) μ₀ C₀)
  (higher : ∀ i ≤ 3, ExteriorAt (fun V => P.parentCoefficient w α A γ J B D G V i)
    (curvatureLimit w α A γ J B) μ₁ C₁)
  (price : ∀ i ≤ 3, ∀ x : Vert n m l, ∀ X, ‖X‖ ≤ chartRadius w α A γ J B/2 →
    Costed K X (P.parentProfile w α A γ J B D G 1 i x))

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit chartRadius
attribute [local irreducible] childPrice parentPrice higherPrice


theorem orderChart_profile (x : Vert n m l) :
    P.orderChart w α A γ J B D G (j+1) (root x) =
      P.parentProfile w α A γ J B D G 1 j x := by
  funext Y
  rw [orderChart,parentOrder,root_projects,parentProfile]

include s₀ p lγ t q₁ q₂ grid hc cells bB size price

theorem grouped_order_cost (hj : j ≤ 4) (x : Vert n m l) (Y : Edge n m l → Color)
    (hY : ‖Y‖ < chartRadius w α A γ J B/2) :
    Costed (groupedPrice (parentPrice w α A γ J B) K j) Y
      (P.orderChart w α A γ J B D G j (root x)) := by
  cases j with
  | zero =>
    exact P.classical_cost w s₀ p lγ t q₁ q₂ grid hc cells bB size (root x) Y
      (hY.trans (half_lt_self (chartRadius_pos bB w α A γ J)))
  | succ i =>
    rw [orderChart_profile]
    exact price i (by omega) x Y hY.le

include base higher p₀ p₁

theorem parentBounds_of_profiles :
    P.ParentBounds w α A γ J B D G (chartRadius w α A γ J B/2) (curvatureLimit w α A γ J B/2)
      (min μ₀ μ₁) (exteriorPrice C₀ C₁) (groupedPrice (parentPrice w α A γ J B) K) := by
  have d := curvatureLimit_pos bB w α A γ J
  have e := exteriorPrice_nonneg C₀ C₁
  refine ⟨half_pos (chartRadius_pos bB w α A γ J),half_pos d,lt_min p₀ p₁,e,
    fun j => P.grouped_order_cost w s₀ p lγ t q₁ q₂ grid hc cells bB size j price,?_⟩
  intro i hi
  cases i with
  | zero =>
    exact exterior_rate base le_rfl (min_le_left ..)
      ((le_abs_self _).trans (le_max_left ..)) e
  | succ i =>
    exact exterior_rate (higher i (by omega)) (half_le_self d.le) (min_le_right ..)
      ((le_abs_self _).trans (le_max_right ..)) e

end KSVacuum.Haar.Forest.Rect.Mesh
