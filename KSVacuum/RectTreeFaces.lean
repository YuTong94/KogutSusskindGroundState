import KSVacuum.RectTreePeriodic
import KSVacuum.RectFlatObserved

/-!
# The cover trace detects all flat face components on the finite torus
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin curl
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
variable {X Y : ℕ} {α : ℝ} (p : g.Repeats N X) (q : f.Repeats M Y)
  (j : CompleteGrid g f c B α) (hc : 0 < c)
open Finset
open Uneven.Slab.Elliptic.PeriodicGrid.Forms
variable (τ u' v' : ℤ)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem horizontal_lift :
    horizontal (lifted A a) τ u' v' = colour (curl (u',v',τ) 0 1 A) a := by
  simp [horizontal,turn,lifted,project,origin,curl,step,colour_add,colour_sub]
  ring

omit [NeZero N] [NeZero M] [NeZero T] in
theorem vertical_lift (t : i ≠ 2) :
    Energy.Flow.vertical (lifted A a) i τ u' v' = colour (curl (u',v',τ) 2 i A) a := by
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    simp [Energy.Flow.vertical,jump,lifted,project,origin,curl,step,colour_add,colour_sub] <;> ring

theorem cover_control (s : Assignment D γ J K) :
    ∑ i, ∑ j, componentSq A a (u',v',τ) i j ≤
      6*K * ∑ t ∈ hood (τ,u',v'), D.value (τ,t) (lifted A a) := by
  have w := s.face _ (lifted_bounded (A := A) a) τ u' v'
  have o := w.1
  have r := w.2 0 (by decide)
  have l := w.2 1 (by decide)
  rw [horizontal_lift] at o
  rw [vertical_lift 0 _ _ _ _ (by decide)] at r
  rw [vertical_lift 1 _ _ _ _ (by decide)] at l
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at o r l
  rw [three_pairs]
  unfold componentSq
  linarith only [o,r,l]

end KSVacuum.Haar.Forest.Rect.TreeChart
