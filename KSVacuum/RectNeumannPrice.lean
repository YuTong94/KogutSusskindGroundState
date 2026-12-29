import KSVacuum.CoarseFrameBandCharge
import KSVacuum.NeumannBandRates

/-!
# One collar and one extensive comparison price for each pitch
-/

noncomputable section
open Filter Topology Metric
open scoped Classical ContDiff NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open Hessian Hessian.Coordinates Real
variable {X Y k r R pad : ℕ} [NeZero X] [NeZero Y]
  {c B β α A ρ z a d : ℝ} {U V : GridLevel X Y c B β} {h : GridMove U V}
  {G F : Entries} {S W W' : ℝ} {x y u : V.Links}

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
  cubeRadius freeRadius zLimit variationBound rowCost actionBound extractionDepth marginDepth

namespace Band

def expense (w : Window k) (α A B β : ℝ) :=
  Neumann.charge (2*min α (rateOf β)) (gapConstant k B)
    (rowCost w α A (rateOf β) (matrixPrice B β))
    (2*actionBound w 1 α A (rateOf β) (matrixPrice B β))
    (2*cubeRadius w α A (rateOf β) (matrixPrice B β) B) (multiplicity k * 8) 3

def price (w : Window k) (α A B β : ℝ) := |expense w α A B β| * (multiplicity k:ℝ)

def BudgetAt (w : Window k) (α A B β a d ρ z : ℝ) :=
  Neumann.BandRates (2*min α (rateOf β)) (gapConstant k B)
    (rowCost w α A (rateOf β) (matrixPrice B β))
    (2*actionBound w 1 α A (rateOf β) (matrixPrice B β))
    (multiplicity k * 8) 3 (tubeWidth w 1) (angleCost k) a d ρ z

theorem price_nonneg (w : Window k) (α A B β : ℝ) : 0 ≤ price w α A B β := by
  unfold price
  positivity

theorem budget_at (w : Window k) (p : 0 < α) (t : 0 < β) (b : 0 < B) (A : ℝ) :
    ∃ a d : ℝ, 0 ≤ a ∧ 0 < d ∧ Weak.small (fun ρ =>
      Weak.small fun z => 0 ≤ rowCost w α A (rateOf β) (matrixPrice B β) →
        BudgetAt w α A B β a d ρ z) :=
  Neumann.band_rates (mul_pos two_pos (lt_min p (show 0 < rateOf β from
    half_pos (half_pos (half_pos t))))) (gapConstant_pos k b)
    (tubeWidth_pos zero_lt_one w) (angleCost_pos k) _ _ _ 3

end Band

end KSVacuum.Haar.Forest.Rect.Mesh
