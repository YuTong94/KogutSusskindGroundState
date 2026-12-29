import KSVacuum.RootedJetPhysical
import KSVacuum.RootedJetPassage
import KSVacuum.RootedJetRepeat
import KSVacuum.VarianceSymmetryOutputs

/-!
# Physical triangular equations on a nested family of growing periods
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

def rowTransfer (R : Energy.Lattice → Series.Slot → Series.Slot → ℝ) : CoverTransfer where
  pitch := k
  parent := P.coverOwner
  children := P.coverChildren
  mem := P.coverChildren_mem _ _
  row := R

def replicatedTransfer (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (i : ℕ) :=
  (P.replica i).finiteTransfer w α A γ J B D i

def RowConvergence (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (R : Energy.Lattice → Series.Slot → Series.Slot → ℝ) : Prop :=
  ∀ x e q, Tendsto (fun i => (P.replicatedTransfer w α A γ J B D i).row x e q) atTop (𝓝 (R x e q))

include p lγ q₁ q₂ grid hc cells bB size

include pA in
theorem replica_rows (lim₀ : P.RowConvergence w α A γ J B D R₀) :
    CoverTransfer.RowLimit atTop (P.replicatedTransfer w α A γ J B D) (P.rowTransfer R₀)
      (14 * |stationaryRate w α A γ J B 1|) where
  scale := Eventually.of_forall fun _ => rfl
  cells _ := Eventually.of_forall fun _ => rfl
  growth x := Eventually.of_forall fun i =>
    (P.replica i).finite_growth w p lγ (repeat_period q₁ _) (repeat_period q₂ _)
      grid hc cells bB ((P.replica_tiling i).parent.fits size) i pA x
  limit := lim₀

include s₀ t symm per

theorem replicated_recursion (hr : r ∈ rowDegrees j) (i : ℕ) :
    P.replicatedJets w α A γ J B D G i j r =
      (P.replicatedTransfer w α A γ J B D i).diagonal j (G j r) +
      P.replicatedJets w α A γ J B D (lowerEntries j r G) i j r :=
  (P.replica i).transfer_recursion w s₀ p lγ t (repeat_period q₁ _) (repeat_period q₂ _)
    grid hc cells bB ((P.replica_tiling i).parent.fits size) i symm hr
    ((per j (row_mem.mp hr).1.orders.1 r).multiply _)

theorem cover_recursion (hr : r ∈ rowDegrees j)
    (lim₀ : P.RowConvergence w α A γ J B D R₀)
    (u : EntryLimit atTop (P.replicatedJets w α A γ J B D G) (P.coverEntries w α A γ J B D G))
    (v : EntryLimit atTop (P.replicatedJets w α A γ J B D (lowerEntries j r G))
      (P.coverEntries w α A γ J B D (lowerEntries j r G))) :
    P.coverEntries w α A γ J B D G j r =
      (P.rowTransfer R₀).diagonal j (G j r) +
      P.coverEntries w α A γ J B D (lowerEntries j r G) j r := by
  have hr₀ := row_mem.mp hr
  have h := P.replica_rows w p lγ q₁ q₂ grid hc cells bB size (bound_nonneg s₀) lim₀
  exact h.recurrence p (by positivity) (s₀ j r hr₀.1 hr₀.2) j
    (Eventually.of_forall (P.replicated_recursion w s₀ p lγ t q₁ q₂ grid hc cells bB size symm per hr))
    (u j r hr₀.1 hr₀.2) (v j r hr₀.1 hr₀.2)

end KSVacuum.Haar.Forest.Rect.Mesh
