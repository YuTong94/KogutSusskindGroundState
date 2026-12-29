import KSVacuum.RectBlockEstimate

/-!
# Geometric data for a single step with its previously accumulated pitch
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
variable {X₀ : Edge n m l → Color}
variable (strict : δ < curvatureLimit w α A γ J B)
variable (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
open Linearized
open Jets
variable (f₀ : Edge N M T) (X₁ : Edge n m l → Color)
open Real
variable {ρ : ℝ} (hρ : 0 < ρ) (ra : RatioOK k E) (lin : P.LinearEstimate D E)
  (ready : Ready w α A γ J B ρ z) (room : FitsWindow n m l (marginDepth w α A γ J B z))
  (curv : Round V (threshold ρ (k*z)))
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms
variable [NeZero X] [NeZero Y]

/-- Two finite rectangular readouts, with the same microscopic rectangle and
the product coupling of the two one-dimensional sampling rules. -/
structure Successor (P : Mesh k N M T n m l) (g f : AxisMap d)
    (X Y : ℕ) [NeZero X] [NeZero Y] (c B β : ℝ) : Prop where
  east : Ordinary P.east
  north : Ordinary P.north
  time : ∀ τ, P.time.axis.t τ = τ*k
  count : T = l*k
  child : PeriodicGrid.Family g f N M X Y c B β
  parent : ∃ (r : ℕ) (a b : AxisMap r), PeriodicGrid.Family a b n m X Y c B β ∧
    Cascade a g P.east.axis ∧ Cascade b f P.north.axis
  tiling : ∃ (L o : ℕ) (_ : NeZero L) (_ : NeZero o), X ∣ L ∧ Y ∣ L ∧
    Nonempty (Tiling g N L o) ∧ Nonempty (Tiling f M L o)

variable (step₀ : P.Successor g f X Y c B β) (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β)

include step₀ grid hc sf r₀ in
theorem Successor.estimate (D : Responses g f c) :
    P.LinearEstimate D (ratePrice B β) := by
  have u := step₀.count
  subst T
  let : NeZero k := ⟨by have := P.east.large; omega⟩
  obtain ⟨_,_,_,f₀,x,y⟩ := step₀.parent
  obtain ⟨L,o,nL,no,h,q,⟨a⟩,⟨b⟩⟩ := step₀.tiling
  exact linear_estimate P step₀.east step₀.north step₀.time β D grid step₀.child f₀ x y
    h q a b hc sf r₀

end KSVacuum.Haar.Forest.Rect.Mesh
