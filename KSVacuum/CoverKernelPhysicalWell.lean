import KSVacuum.CoverKernelStation

/-!
# A genuine cover for the classical and effective stationary Hessians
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
variable (w : Mesh.Window k) {γ J B : ℝ} {F : (P.Scalar → ℝ) → ℝ} {U : Tower P.Scalar}

attribute [local irreducible] Mesh.totalCost Mesh.supplementCost Mesh.forceLimit Mesh.tolerance
variable (V : Edge n m l → GroupQ)
variable {g f : Uneven.AxisMap d} {c β δ z σ : ℝ} {X Y : ℕ}
    {D₀ : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α R) (p : 0 < α)
    (lγ : 0 < γ) (t : Mesh.ClassicalSymmetry G)
    (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (cells : Assignment D₀ γ J (8192*B))
    (bB : 0 < B) (b₀ : Rect.Curvature V δ) (size : Mesh.FitsWindow n m l (depth w α R γ J B))
    (small : δ ≤ Mesh.curvatureLimit w α R γ J B)

include s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small

attribute [local irreducible] Mesh.effective Mesh.classical effectiveTower classicalTower listRate

theorem classical_stationary (hσ : |σ| ≤ 1) :
    AtPoint P w α R γ J B (P.classical w D₀ G σ V)
      (classicalTower P w V (inner_pos w) (inner_lt w) D₀ G σ) := by
  obtain ⟨o,v⟩ := depth_bounds w size
  apply station P w (P.classical_well V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ o small)
    v p lγ
  intro u e
  exact classical_uniform P w V (inner_pos w) (inner_lt w) (Mesh.jetBound w 2)
    (b₀.mono (small.trans (Mesh.curvatureLimit_le ..))) p s₀ e cells lγ hσ

theorem effective_stationary (nz : z ≠ 0) (dz : |z| ≤ Mesh.zLimit w α R γ J B) :
    AtPoint P w α R γ J B (P.effective w D₀ G z V)
      (effectiveTower P w V (inner_pos w) (inner_lt w) D₀ G z) := by
  obtain ⟨o,v⟩ := depth_bounds w size
  apply station P w (P.effective_well V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ o small nz dz)
    v p lγ
  intro u e
  exact effective_uniform P w V (inner_pos w) (inner_lt w) (Mesh.jetBound w 2)
    (b₀.mono (small.trans (Mesh.curvatureLimit_le ..))) p s₀ e cells lγ nz
      (Mesh.small_bills bB dz).1

end Physical

end KSVacuum.Hessian.Cover
