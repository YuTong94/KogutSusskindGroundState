import KSVacuum.RootedJetResponseTower
import KSVacuum.CoverKernelSpanCopies

/-!
# The diagonal and its rate for the actual limiting coefficients at one step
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
variable [NeZero X] [NeZero Y] (data₀ : P.StepData g f X Y c B β)

omit [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] in
theorem parent_count (v : Energy.Lattice) (h : 8 ≤ C) :
    ((P.coverChildren v).card:ℝ) ≤ C * (k:ℝ)^3 := by
  have a : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := P.east.large; omega)
  calc
    _ ≤ ((k:ℝ)+1)^3 := by exact_mod_cast P.coverChildren_card v
    _ ≤ (2*(k:ℝ))^3 := by gcongr; linarith
    _ = 8*(k:ℝ)^3 := by ring
    _ ≤ C*(k:ℝ)^3 := by gcongr

include p lγ cells bB size data₀

include pA in
theorem StepData.convergence :
    P.RowConvergence w α A γ J B D (P.responseLimit w α A γ J B D) :=
  P.response_convergence w p lγ data₀.grids.child.east.toRepeats data₀.grids.child.north.toRepeats
    data₀.cover data₀.aspect cells bB size pA data₀.rate (data₀.replica_sharp P D)
    (by have := data₀.rate.pos; positivity : 0 < β/2/2/2) le_rfl

include pA hμ eμ C₀ in
theorem StepData.control (h : 8 ≤ C) :
    (P.coverStep w α A γ J B D).Control C μ := by
  refine ⟨?_,fun v => P.parent_count v h,?_⟩
  · change (2:ℝ) ≤ k
    exact_mod_cast (show 2 ≤ k by have := P.east.large; omega)
  exact P.cover_rows w p lγ data₀.grids.child.east.toRepeats data₀.grids.child.north.toRepeats
    data₀.cover data₀.aspect cells bB size pA data₀.rate (data₀.replica_sharp P D)
    hμ eμ C₀

include s₀ t symm per in
theorem StepData.equation (hr : r ∈ rowDegrees j) :
    P.coverEntries w α A γ J B D G j r =
      (P.coverStep w α A γ J B D).diagonal j (G j r) +
      P.coverEntries w α A γ J B D (lowerEntries j r G) j r :=
  P.physical_equation w s₀ p lγ t data₀.grids.child.east.toRepeats data₀.grids.child.north.toRepeats
    data₀.cover data₀.aspect cells bB size symm per hr
    (data₀.convergence P w p lγ cells bB size (bound_nonneg s₀))

end KSVacuum.Haar.Forest.Rect.Mesh
