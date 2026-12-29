import KSVacuum.RootedJetTower

/-!
# Convergence of the physical response matrices for a step with sharp replicas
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
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
variable {j : ℕ} {F : Coefficient r} {R₀ : Energy.Lattice → Series.Slot → Series.Slot → ℝ}
  (pA : 0 ≤ A) (symm : SlotSymmetry G) (gs : LowerSymmetry G)
  (per : RepeatingOutputs N M T G)
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
open Linearized Uneven.Slab.Elliptic
open PeriodicGrid
variable (Z : Edge n m l → Color)
variable {μ C : ℝ} (r₀ : Uneven.Slab.Elliptic.Rate B β)
  (sharp : ∀ i, SharpEstimate (P.replica i) D B β)
  (hμ : 0 < μ) (eμ : μ ≤ β/2/2/2) (C₀ : rowBase (cost29 B β) μ ≤ C)

def responseLimit (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (x : Energy.Lattice) (i a : Series.Slot) :=
  limUnder atTop (fun j => (P.replicatedTransfer w α A γ J B D j).row x i a)

def coverStep (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) :=
  P.rowTransfer (P.responseLimit w α A γ J B D)

def responseTower : LiftTower N M T n m l where
  pitch := k
  parent := P.coverOwner
  owner j := (P.replica j).parentCell
  lift j := (P.replica j).responseLift w α A γ J B D
  projects j x := (P.replica j).coverOwner_projects x
  copies {i _j} h := (P.replica_nested h).response w p lγ (repeat_period q₁ _) (repeat_period q₂ _)
    grid hc cells bB ((P.replica_tiling i).parent.fits size) pA

include p lγ q₁ q₂ grid hc cells bB size pA

theorem replica_matrix_eq (j : ℕ) (x : Energy.Lattice) :
    (P.responseTower w p lγ q₁ q₂ grid hc cells bB size pA).matrix j x =
      (P.replicatedTransfer w α A γ J B D j).row x :=
  (P.replica j).boxMatrix_apply w α A γ J B D j (P.coverOwner x) x

theorem replica_row_eq (x : Energy.Lattice) :
    (P.responseTower w p lγ q₁ q₂ grid hc cells bB size pA).limitRow x = P.responseLimit w α A γ J B D x := by
  funext i a
  simp only [LiftTower.limitRow,P.replica_matrix_eq w p lγ q₁ q₂ grid hc cells bB size pA,responseLimit]

include r₀ sharp

theorem response_tower_bound :
    (P.responseTower w p lγ q₁ q₂ grid hc cells bB size pA).Bounds β (cost29 B β) :=
  fun j => (P.replica j).response_bound w p lγ (repeat_period q₁ _) (repeat_period q₂ _)
    grid hc cells bB ((P.replica_tiling j).parent.fits size) pA (sharp j) r₀

include hμ eμ

theorem response_convergence : P.RowConvergence w α A γ J B D (P.responseLimit w α A γ J B D) := by
  have b := P.response_tower_bound w p lγ q₁ q₂ grid hc cells bB size pA r₀ sharp
  intro x i a
  have t := LiftTower.converges x i a b hμ eμ
  simp only [P.replica_matrix_eq w p lγ q₁ q₂ grid hc cells bB size pA,P.replica_row_eq w p lγ q₁ q₂ grid hc cells bB size pA] at t
  exact t

include C₀ in
theorem cover_rows (x : Energy.Lattice) :
    SlotRows C μ k x (P.coverOwner x) (P.responseLimit w α A γ J B D x) := by
  have t := LiftTower.rows x (P.response_tower_bound w p lγ q₁ q₂ grid hc cells bB size pA r₀ sharp) hμ eμ C₀
  rw [P.replica_row_eq w p lγ q₁ q₂ grid hc cells bB size pA] at t
  exact t

end KSVacuum.Haar.Forest.Rect.Mesh
