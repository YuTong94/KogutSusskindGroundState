import KSVacuum.RootedJetProductLimit
import KSVacuum.RootedJetTowerFrame

/-!
# Composing two limits through the finite intermediate index box
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T n m l k : ℕ} {β E μ C : ℝ}
  (x v : Energy.Lattice) (i a : Series.Slot)
variable {n' m' l' : ℕ} (τ : LiftTower N M T n m l) (σ : LiftTower n m l n' m' l')
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] [NeZero n'] [NeZero m'] [NeZero l']

namespace LiftTower

variable {τ : LiftTower N M T n m l}
  (h : τ.Bounds β E) (p : 0 < μ) (q : μ ≤ β/2/2/2)
  (z : rowBase E μ ≤ C)

include h p q z in
omit [NeZero n'] [NeZero m'] [NeZero l'] in
theorem matrix_rows (j : ℕ) : SlotRows C μ τ.pitch x (τ.parent x) (τ.matrix j x) :=
  (h j).rows p.le q (τ.parent x) x (replica_fits j) (τ.projects j x) z

variable {σ : LiftTower n m l n' m' l'} (w : σ.Bounds β E)

include h w p q

theorem product_convergence :
    Tendsto (fun j => rowCompose (τ.matrix j x) (σ.matrix j (τ.parent x)) i a) atTop
      (𝓝 (rowCompose (τ.limitRow x) (σ.limitRow (τ.parent x)) i a)) := by
  have m : 0 ≤ rowBase E μ := rowBase_nonneg (h 0).nonneg μ
  have z₀ := le_refl (rowBase E μ)
  have r : (2:ℝ) ≤ σ.pitch := by exact_mod_cast (w 0).large
  exact product_limit p m r (rows x h p q z₀) (rows (τ.parent x) w p q z₀) i a
    (matrix_rows x h p q z₀) (matrix_rows (τ.parent x) w p q z₀)
    (fun y => converges x i y h p q) (fun y => converges (τ.parent x) y a w p q)

end LiftTower

end KSVacuum.Haar.Forest.Rect.Mesh
