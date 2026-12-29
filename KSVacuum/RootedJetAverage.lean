import KSVacuum.RootedJetRows
import KSVacuum.MinimumPathTransfer
import KSVacuum.RectHomotopyCost

/-!
# Passing the diagonal identity through the stationary homotopy integral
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
variable (Z : Edge n m l → Color) (h : ℝ)
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
  (hs : σ ∈ Set.Ioo (0:ℝ) 1)
open Perturbed.Variance.Roots
variable {τ H₀ : ℝ} {F : Coefficient r} (hF : Controlled F τ H₀) (hp : 0 < τ)
variable {G' : Entries} {s' : ℝ} {o j₀ : ℕ}
  (s₁ : Series.Admissible G' α A) (t₁ : ClassicalSymmetry G') (hs' : |s'| ≤ 1)
open Linearized
variable {q : ℕ}
variable (a : Earlier j₀ r G G')
open MinimumPath
attribute [local irreducible] graphPrice pathPrice jointPrice higherPrice childPrice parentPrice

def cellProfile (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (x : Vert N M T) (X : Edge n m l → Color) :=
  P.childValue w α A γ J B D G (shiftedParent 1 X) x

include cells lγ in
theorem cell_split (α A : ℝ) (G : Entries) :
    P.cellProfile w α A γ J B D G x =
      P.vertex w α A γ J B D G 0 x (tensor D) + meanPath (P.pathFunction w α A γ J B D G 1 x) := by
  funext X
  rw [cellProfile,childValue,Pi.add_apply,← tensor_evaluates _ cells lγ]
  rfl

include s₀ p lγ cells bB size t q₁ q₂ grid hc

theorem homotopy_formula (r : ℕ) :
    PathFormula (P.pathFunction w α A γ J B D G 1 x) 0 r := by
  let S := ball (0 : Edge n m l → Color) (chartRadius w α A γ J B)
  have y : (0 : Edge n m l → Color) ∈ S := mem_ball_self (chartRadius_pos bB w α A γ J)
  have sm := (half_pos (curvatureLimit_pos bB w α A γ J)).le
  have u (Z : Edge n m l → Color) (e : Z ∈ S) (s : ℝ) (h : s ∈ Set.Ioo (0:ℝ) 1) :=
    P.path_smooth x 1 w s₀ p lγ t q₁ q₂ grid hc cells bB (trivial n m l) size sm
      (mem_ball_zero_iff.mp e).le h
  have v (Z : Edge n m l → Color) (e : Z ∈ S) (s : ℝ) (h : s ∈ Set.Ioo (0:ℝ) 1) :=
    (P.path_cost x 1 w s₀ p lγ t ((abs_of_pos h.1).trans_le h.2.le)
      q₁ q₂ grid hc cells bB (trivial n m l) size sm (mem_ball_zero_iff.mp e).le).bound
  exact path_formula isOpen_ball y u v r

theorem cell_jet (r : ℕ) :
    iteratedFDeriv ℝ r (P.cellProfile w α A γ J B D G x) 0 =
      iteratedFDeriv ℝ r (P.vertex w α A γ J B D G 0 x (tensor D)) 0 +
      iteratedFDeriv ℝ r (meanPath (P.pathFunction w α A γ J B D G 1 x)) 0 := by
  have u := P.vertex_flat x w s₀ p lγ t (σ := 0) (by norm_num) q₁ q₂ grid hc cells bB size
    (tensor_bound cells lγ) lγ
  have j := P.path_integrated x 1 w s₀ p lγ t q₁ q₂ grid hc cells bB (trivial n m l)
    size (half_pos (curvatureLimit_pos bB w α A γ J)).le
    (X₀ := 0) (by rw [norm_zero]; exact chartRadius_pos bB w α A γ J)
  rw [P.cell_split x w lγ cells,iteratedFDeriv_add_apply
    (u.smooth.of_le (by simp)) (j.smooth.of_le (by simp))]

include s₁ t₁ in
theorem cell_diagonal (a : Earlier 0 r G G') (hr : r ∈ rowDegrees 0) :
    iteratedFDeriv ℝ r (P.cellProfile w α A γ J B D G x) 0 -
      iteratedFDeriv ℝ r (P.cellProfile w α A γ J B D G' x) 0 =
    P.principal w α A γ J B D x (G 0 r) - P.principal w α A γ J B D x (G' 0 r) := by
  have y : P.vertex w α A γ J B D G 0 x (tensor D) =
      P.vertex w α A γ J B D G' 0 x (tensor D) := by
    rw [vertex,vertex,P.graph_initial w α A γ J B D G G']
  rw [P.cell_jet x w s₀ p lγ t q₁ q₂ grid hc cells bB size,
    P.cell_jet x w s₁ p lγ t₁ q₁ q₂ grid hc cells bB size,y,add_sub_add_left_eq_sub]
  apply PathFormula.difference (P.homotopy_formula x w s₀ p lγ t q₁ q₂ grid hc cells bB size r)
    (P.homotopy_formula x w s₁ p lγ t₁ q₁ q₂ grid hc cells bB size r)
  intro y hy
  exact P.row_diagonal x w s₀ p lγ t ((abs_of_pos hy.1).trans_le hy.2.le)
    q₁ q₂ grid hc cells bB size s₁ t₁ a hr

end KSVacuum.Haar.Forest.Rect.Mesh
