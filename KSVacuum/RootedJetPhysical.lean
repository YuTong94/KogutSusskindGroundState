import KSVacuum.RootedJetFibres
import KSVacuum.RootedJetLift
import KSVacuum.RootedJetRank

/-!
# The actual finite recursion as a transfer on infinite labels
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
open Uneven.Slab.Elliptic.Exhaustion hiding origin
variable (L₀ : ℕ)
variable (pA : 0 ≤ A) (b₁ : Series.Slot) (Z₁ : Fin r → Edge n m l → Color)
variable (v₀ x₀ : Energy.Lattice)

def finiteTransfer (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (L : ℕ) :
    CoverTransfer where
  pitch := k
  parent := P.coverOwner
  children := P.coverChildren
  mem := P.coverChildren_mem _ _
  row x := P.coverBoxRow w α A γ J B D L (P.coverOwner x) x

theorem physical_action (α A γ J B : ℝ) (D : Responses g f c)
    (b : RepeatingEntry N M T F) (j : ℕ) :
    (P.finiteTransfer w α A γ J B D L₀).diagonal j F = P.boxAction w α A γ J B D L₀ j F := by
  funext v q
  simp only [CoverTransfer.diagonal,finiteTransfer,boxAction]
  congr 1
  refine sum_bij (fun x _ => project N M T x) ?_ (P.child_injective v) ?_ ?_
  · intro x e
    exact mem_filter.mpr ⟨mem_univ _,by rw [P.coverOwner_projects,(P.coverChildren_mem _ _).mp e]⟩
  · intro x e
    obtain ⟨y,hy,h⟩ := P.child_surjective v x (mem_filter.mp e).2
    exact ⟨y,hy,h⟩
  intro x e
  rw [(P.coverChildren_mem _ _).mp e]
  exact (P.box_reindex w L₀ v x α A γ J B D b q).symm

include s₀ p lγ cells bB size t q₁ q₂ grid hc in
theorem transfer_recursion (symm : SlotSymmetry G) (hr : r ∈ rowDegrees j₀)
    (b : RepeatingEntry N M T (G j₀ r)) :
    P.rescaledJets w α A γ J B D G L₀ j₀ r =
      (P.finiteTransfer w α A γ J B D L₀).diagonal j₀ (G j₀ r) +
      P.rescaledJets w α A γ J B D (lowerEntries j₀ r G) L₀ j₀ r := by
  rw [P.physical_action w L₀ α A γ J B D b]
  exact P.box_recursion w s₀ p lγ t q₁ q₂ grid hc cells bB size L₀ symm hr

include p lγ cells bB size q₁ q₂ grid hc pA in
theorem finite_growth (x : Energy.Lattice) :
    QuadraticGrowth (14 * |stationaryRate w α A γ J B 1|) x
      ((P.finiteTransfer w α A γ J B D L₀).row x) :=
  P.coverBoxRow_growth w p lγ q₁ q₂ grid hc cells bB size L₀ pA _ _

end KSVacuum.Haar.Forest.Rect.Mesh
