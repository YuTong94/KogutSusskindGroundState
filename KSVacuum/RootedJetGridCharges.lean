import KSVacuum.RootedJetGridExpenses

/-!
# The number of grid moves does not enter the constant in the history error
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
open Finset
open Linearized
variable {W : Finset (Σ k : ℕ, Window k)} {ρ τ H : ℝ}
  {U V : GridLevel X Y c B β} (h : GridMove U V)
variable {z : ℕ → ℝ} (s : t.Spacings z) (p : 0 < z 0)
  (a : i ≤ n) (u : t.Uses W)

attribute [local irreducible] physicalCharge

def windowCharge (W : Finset (Σ k : ℕ, Window k)) (α A B β ρ : ℝ) :=
  ∑ x ∈ W, |2 * physicalCharge x.2 α A B β ρ|

theorem windowCharge_nonneg :
    0 ≤ windowCharge W α A B β ρ :=
  sum_nonneg fun _ _ => abs_nonneg _

namespace GridRun
include u

theorem charge_le (i : ℕ) (e : i < n) : t.charges α A ρ i ≤ windowCharge W α A B β ρ := by
  rw [charges,dite_eq_left e]
  exact (le_abs_self _).trans
    (single_le_sum (f := fun x : Σ k : ℕ, Window k => |2 * physicalCharge x.2 α A B β ρ|)
      (fun _ _ => abs_nonneg _) (u i e))

include s p a in
theorem accumulated {D E : ℝ} (d : 0 ≤ D) (e : E ≤ D * (t.level 0).sites * z 0 ^ 4) :
    E + (∑ j ∈ range i, GridMove.expense (t.level j) (z j) (t.charges α A ρ j)) ≤
      4 * (D + windowCharge W α A B β ρ) * (t.level i).sites * z i ^ 4 :=
  t.total_error s p a windowCharge_nonneg (t.charge_le u) d e

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
