import KSVacuum.RootedJetGridSpacing

/-!
# A logarithmic upper bound for both localization windows in a grid move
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

def boxFactor (μ : ℝ) := |5/μ| + 11

theorem boxFactor_pos (μ : ℝ) : 0 < boxFactor μ := by unfold boxFactor; positivity

include hz in
theorem treeDepth_le (μ : ℝ) :
    (treeDepth μ z:ℝ) ≤ boxFactor μ * Weak.R z := by
  have e := zero_le_one.trans hz
  have u : 5/μ * Weak.R z ≤ |5/μ| * Weak.R z :=
    mul_le_mul_of_nonneg_right (le_abs_self _) e
  have d := Nat.ceil_lt_add_one (mul_nonneg (abs_nonneg (5/μ)) e)
  have c : (logBox μ z:ℝ) ≤ ⌈|5/μ| * Weak.R z⌉₊ := Nat.cast_le.mpr (Nat.ceil_mono u)
  rw [treeDepth,Nat.cast_add,Nat.cast_ofNat,boxFactor]
  linarith only [hz,c,d]

def depthFactor (w : Window k) (α A B β μ : ℝ) :=
  (depthAt w α A (rateOf β) (matrixPrice B β) B:ℝ) +
    boxFactor (influenceRate w α A (rateOf β) (matrixPrice B β) B) + boxFactor μ

include hz in
theorem extractionDepth_le (α A B β μ : ℝ) :
    (extractionDepth w α A B β μ z:ℝ) ≤ depthFactor w α A B β μ * Weak.R z := by
  let d := depthAt w α A (rateOf β) (matrixPrice B β) B
  let v := influenceRate w α A (rateOf β) (matrixPrice B β) B
  have p := zero_le_one.trans hz
  have e : (d:ℝ) ≤ d * Weak.R z := le_mul_of_one_le_right (Nat.cast_nonneg _) hz
  have t := mul_nonneg (boxFactor_pos v).le p
  have u := mul_nonneg (boxFactor_pos μ).le p
  change ((max (max d (treeDepth v z)) (treeDepth μ z):ℕ):ℝ) ≤
    (d + boxFactor v + boxFactor μ) * Weak.R z
  rw [Nat.cast_max,Nat.cast_max,add_mul,add_mul]
  have h : (0:ℝ) ≤ d * Weak.R z := mul_nonneg (Nat.cast_nonneg _) p
  exact max_le (max_le (by linarith only [e,t,u])
    (by linarith only [treeDepth_le hz v,h,u])) (by linarith only [treeDepth_le hz μ,h,t])

end KSVacuum.Haar.Forest.Rect.Mesh
