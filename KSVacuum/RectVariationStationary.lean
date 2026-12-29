import KSVacuum.RectVariationGap

/-!
# The stationary point and quadratic partition at every sufficiently regular parent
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
include s₀ p lγ cells bB b₀ size small t q₁ q₂ grid hc

include hσ in
theorem minimum_classical :
    ∃ y, Basin (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) 3 (P.classical w D G σ V) y :=
  P.classical_basin V w s₀ p lγ t (b₀.mono (small.trans (curvatureLimit_le _ _ _ _ _ _)))
    hσ (P.forestWindows V) q₁ q₂ grid hc cells bB
    (P.verify_frames V w s₀ p lγ hσ cells bB b₀ size small)

theorem minimum_effective (e : z ≠ 0) (d : |z| ≤ zLimit w α A γ J B) :
    ∃ y, Basin (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) 3 (P.effective w D G z V) y :=
  P.effective_basin V w s₀ p lγ t (b₀.mono (small.trans (curvatureLimit_le _ _ _ _ _ _)))
    (P.forestWindows V) q₁ q₂ grid hc cells bB
    (P.verify_frames V w s₀ p lγ (σ := 1) (by simp) cells bB b₀ size small) e d

end KSVacuum.Haar.Forest.Rect.Mesh
