import KSVacuum.RootedJetGridLog

/-!
# A single logarithmic period test for the full list of allowed pitches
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
variable {k : ℕ} {z : ℝ} (w : Window k) (hz : 1 ≤ Weak.R z)
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
attribute [local irreducible] physicalRate influenceRate depthAt

def periodFactor (W : Finset (Σ k : ℕ, Window k)) (α A B β : ℝ) :=
  2 * (1 + ∑ x ∈ W, |depthFactor x.2 α A B β (physicalRate x.2 α A B β)|)

theorem periodFactor_pos : 0 < periodFactor W α A B β := by
  unfold periodFactor
  have u := sum_nonneg (s := W)
    (f := fun x => |depthFactor x.2 α A B β (physicalRate x.2 α A B β)|)
    (fun _ _ => abs_nonneg _)
  positivity

theorem GridMove.depth_le (a : h.windowData ∈ W) (α A : ℝ) (hz : 1 ≤ Weak.R z) :
    ((2 * (extractionDepth h.w α A B β (physicalRate h.w α A B β) z + 1):ℕ):ℝ) ≤
      periodFactor W α A B β * Weak.R z := by
  let f (x : Σ k : ℕ, Window k) := depthFactor x.2 α A B β (physicalRate x.2 α A B β)
  have e : f h.windowData ≤ ∑ x ∈ W, |f x| :=
    (le_abs_self _).trans (single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) a)
  have t := (extractionDepth_le h.w hz α A B β (physicalRate h.w α A B β)).trans
    (mul_le_mul_of_nonneg_right e (zero_le_one.trans hz))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  change _ ≤ 2 * (1 + ∑ x ∈ W, |f x|) * Weak.R z
  linarith only [hz,t]

theorem GridMove.room_of_period (a : h.windowData ∈ W) (hz : 1 ≤ Weak.R z)
    (e : periodFactor W α A B β * Weak.R z < V.N)
    (d : periodFactor W α A B β * Weak.R z < V.M)
    (b : periodFactor W α A B β * Weak.R z < V.T) :
    h.Room α A z := by
  have u := h.depth_le a α A hz
  exact ⟨Nat.cast_lt.mp (u.trans_lt e),Nat.cast_lt.mp (u.trans_lt d),Nat.cast_lt.mp (u.trans_lt b)⟩

end KSVacuum.Haar.Forest.Rect.Mesh
