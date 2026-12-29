import KSVacuum.RootedJetCurl

/-!
# The full-span bound on each tree slot for exponential parent data
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Mesh TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow Real
variable {k n m l r N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  {φ : Vert N M T → Vert n m l}
  {L : (Edge n m l → Color) → Edge N M T → ℍ}
  {β E μ δ : ℝ} {X : Edge n m l → Color} {x y : Vert N M T}
variable (g : CurlBound k β E φ L) (p : 0 ≤ μ) (q : μ ≤ β/2/2/2)
  (u : 0 ≤ δ) (v : Energy.Lattice) (i : Series.Slot)

def rowBase (E μ : ℝ) := logCost * 2 * E * exp (3*μ)

theorem rowBase_nonneg (t : 0 ≤ E) (μ : ℝ) : 0 ≤ rowBase E μ := by
  unfold rowBase
  have := logCost_pos
  positivity

theorem rowBase_increase (t : 0 ≤ E) (p : 0 ≤ μ) : rowBase E 0 ≤ rowBase E μ := by
  unfold rowBase
  have := logCost_pos
  gcongr

include g
omit [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] in
theorem CurlBound.amplitude (t : 0 ≤ δ) (μ : ℝ) :
    logCost * (2*r*(curlRate k E * (δ * exp μ * exp (μ * (r/(k:ℝ)+2))))) ≤
      δ * (exp (μ*r/k) * (Local.amplitude (rowBase E μ) k * (1+(r:ℝ))^2)) := by
  have z : 0 ≤ logCost * 2 * curlRate k E * δ * exp (μ*r/k) * exp (3*μ) := by
    have := logCost_pos
    have := g.price
    positivity
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right
    (show (r:ℝ) ≤ (1+(r:ℝ))^2 by nlinarith [Nat.cast_nonneg (α := ℝ) r]) z) ?_)
  · rw [show μ * (r/(k:ℝ)+2) = μ*r/k + 2*μ by ring,exp_add,
      show 3*μ = μ+2*μ by ring,exp_add μ]
    exact le_of_eq (by ring)
  · unfold Local.amplitude rowBase curlRate
    exact le_of_eq (by ring)

omit [NeZero n] [NeZero m] [NeZero l] in
include p q u in
theorem CurlBound.reading (b : Growing (φ (project N M T v)) (8*μ) (δ * exp μ) X) :
    |(TreeChart.reading v (L X) i.2 i.1).re| ≤
      δ * (exp (μ*slotDistance v i/k) *
        (Local.amplitude (rowBase E μ) k * (1+(slotDistance v i:ℝ))^2)) := by
  have a := g.local_colour p q (mul_nonneg u (exp_pos _).le) b _ i.1.2.1 i.2
    (in_radius v i.1).1
  exact a.trans (g.amplitude u μ)

end KSVacuum.Haar.Forest.Rect.Linearized
