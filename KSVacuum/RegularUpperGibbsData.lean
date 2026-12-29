import KSVacuum.RegularUpperGibbsCube
import KSVacuum.CoarseFrameBandPins
import KSVacuum.NeumannChart

/-!
# The analytic data required for the three physical Gibbs laws
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Neumann MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A ρ z S W W' : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

namespace GridMove


/-- All three potentials use the same scalar cube. Each agrees with its
actual parent energy on this cube. The two source cutoffs are strict. -/
structure BandData (h : GridMove U V) (α A ρ z : ℝ) (G : Entries) (r : ℕ)
    (x y u : V.Links) (cost : ℝ) where
  D : Box h.P.Scalar
  F : Potential h.P.Scalar
  Q : Potential h.P.Scalar
  W : Potential h.P.Scalar
  w : h.P.Scalar → ℝ
  α' : ℝ
  c' : ℝ
  m₀ : ℝ
  C : ℝ
  R₀ : ℝ
  V' : ℝ
  h' : ℕ
  b : ℝ
  A' : ℝ
  carrier : D.carrier = h.fullCube α A
  eq₀ : Set.EqOn F.U (h.P.effective h.w U.D G z u) D.carrier
  eq₁ : Set.EqOn Q.U (h.P.effective h.w U.D G z x) D.carrier
  eq₂ : Set.EqOn W.U (h.P.effective h.w U.D G z y) D.carrier
  compares : Neumann.Comparison (Band.rightPins h.P r) (Band.leftPins h.P r)
    D F Q W h.P.scalarGrid α' c' m₀ C R₀ V' h' (A'*log (1/z)) z
  cutoff : Neumann.Ready α' c' m₀ C V' h' b A' z
  positive : 0 < b
  bill : Neumann.charge α' c' m₀ C R₀ V' h' * (Fintype.card h.P.Scalar : ℝ) *
    (z^4 + Scales.tail (c'*(thin α' c' m₀ V' h' b)^2/8) z) ≤ cost
  center : Center D F w
  strict₁ : Source D Q (h.P.tube h.w x (threshold ρ z))
    (fun j : Pins (Band.leftPins h.P r) => j.val.val)
    (Cube.width (thin α' c' m₀ V' h' b) z)
  strict₂ : Source D W (h.P.tube h.w y (threshold ρ z))
    (fun j : Pins (Band.rightPins h.P r) => j.val)
    (Cube.width (thin α' c' m₀ V' h' b) z)
  margin : ∀ j, D.lo j + Cube.width b z ≤ w j ∧ w j + Cube.width b z ≤ D.hi j
  regular : Neumann.window w (Cube.width b z) Set.univ ⊆ h.P.tube h.w u (threshold 1 z)

end GridMove

end KSVacuum.Haar.Forest.Rect.Mesh
