import KSVacuum.RectJetPull

/-!
# One numerical bound for each derivative order, tensor degree and positive rate
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}
open Atlas
variable {U V : E → GroupQ}
open TreeChart
variable {N M T : ℕ} {W : E → Edge N M T → GroupQ}
  (h : ∀ e, Link n (fun t => W t e) D)
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow TreeChart.Series
variable {d : ℕ} (v : Energy.Lattice) (I : Slots d)
  {α β R : ℝ} {P : Coefficient d} (b : LogBound n C) (p : 0 < α)
variable (s : Controlled P α R)
variable {u : E} (t : ∀ e, AtLink n u (fun z => W z e) D)

def scaleCost (n d : ℕ) (α : ℝ) :=
  ∑ j ∈ Finset.range (n+1), |price n d j (logs n).choose (retract_bound n).choose α|

theorem scaleCost_nonneg (n d : ℕ) (α : ℝ) : 0 ≤ scaleCost n d α :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem cost_le {j : ℕ} (u : j ≤ n) :
    price n d j (logs n).choose (retract_bound n).choose α ≤ scaleCost n d α :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun i =>
    |price n d i (logs n).choose (retract_bound n).choose α|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le u)))

variable [NeZero N] [NeZero M] [NeZero T]
include t s p

theorem pulled_root (l : 0 ≤ R) :
    At n u (fun t => evaluate P v (W t)) (n.factorial * (scaleCost n d α * R)) D := by
  have a := (logs n).choose_spec
  have z := (retract_bound n).choose_spec.2
  have q := fun i => chart_bound (W u) i z
  refine pull_estimate t (H := evaluate P v) (t (project N M T v,0)).scale
    (mul_nonneg (scaleCost_nonneg _ _ _) l) (rooted q v a p s) ?_
  exact fun _ r x => (rooted_bound q v a p s r x).trans (mul_le_mul_of_nonneg_right (cost_le r) l)

def unitCost (n d : ℕ) (α D : ℝ) := (n.factorial:ℝ) * scaleCost n d α * D^n

theorem pulled_cost (l : 0 ≤ R) :
    ‖iteratedFDeriv ℝ n (fun t => evaluate P v (W t)) u‖ ≤ unitCost n d α D * R := by
  refine ((pulled_root v p s t l).bound n le_rfl).trans_eq ?_
  unfold unitCost
  ring

end KSVacuum.Haar.Forest.Rect.Jets
