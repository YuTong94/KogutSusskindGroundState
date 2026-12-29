import KSVacuum.CoverKernelFiniteLog
import KSVacuum.CoverKernelSheets
import KSVacuum.VarianceRootFirst

/-!
# At the first rooted order, only the determinant block has a trace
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

variable {n m l : ℕ} (P : Mesh k N M T n m l)

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

open Energy.Flow Coordinates
open scoped MatrixOrder
open Perturbed.Variance Perturbed.Variance.Roots
variable (w : Mesh.Window k) {γ J B : ℝ}
variable (V : Edge n m l → GroupQ) {g f : Uneven.AxisMap d} {c β δ : ℝ} {X Y : ℕ}
    {Y₀ : Responses g f c} {G : Entries}


structure First (α R γ J B : ℝ) (Y₀ : Responses g f c) (G : Entries) : Prop where
  positive : (P.saddleHessian w α R γ J B Y₀ G V).PosDef
  localize : Localized P.scalarGrid (2*min α γ) (Linearized.gapConstant k B)
    (Mesh.rowCost w α R γ J) (P.saddleHessian w α R γ J B Y₀ G V)
  raw : ∀ i : P.RawRoot, P.bulkRootCoefficient w α R γ J B Y₀ G V (.inl i) 0 =
    P.rawTerm w G V i 0 (P.saddle w α R γ J B Y₀ G 1 V)
  chart : ∀ i : P.Residual, P.bulkRootCoefficient w α R γ J B Y₀ G V (.inr i) 0 =
    ∑ a : Fin 3, (1/2:ℝ)*cfc log (P.saddleHessian w α R γ J B Y₀ G V) (i,a) (i,a)

attribute [local irreducible] Mesh.freeRadius Mesh.rowCost Mesh.eleven Mesh.curvatureLimit

theorem first (s₀ : Series.Admissible G α R) (p : 0 < α) (lγ : 0 < γ)
    (t : Mesh.ClassicalSymmetry G) (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (cells : Assignment Y₀ γ J (8192*B))
    (bB : 0 < B) (b₀ : Rect.Curvature V δ)
    (size : Mesh.FitsWindow n m l (Mesh.depthAt w α R γ J B))
    (small : δ ≤ Mesh.curvatureLimit w α R γ J B) : First P w V α R γ J B Y₀ G := by
  have q := P.classical_well V w s₀ p lγ t (σ:=1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  refine ⟨posdef q.localized.positive q.localized.gap
    (Coordinates.symmetric (q.smooth _ q.basin.mem)),q.localized,
    P.first_raw_root V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small,?_⟩
  intro i
  rw [P.first_chart_root V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small]
  have e : (fun x y : P.Scalar => Classical.propDecidable (x = y)) =
      (fun x y : P.Residual × Fin 3 => instDecidableEqProd x y) := Subsingleton.elim _ _
  rw [e]
  exact determinant_block_zero q (Mesh.free_pos bB w α R γ J) (lt_min p lγ)
    (fun _ => P.leading_orders V w s₀ p lγ cells b₀ small) i

end Physical

end KSVacuum.Hessian.Cover
