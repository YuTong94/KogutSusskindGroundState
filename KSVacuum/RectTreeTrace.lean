import KSVacuum.RectTreeFaces
import KSVacuum.RectTreeHood
import KSVacuum.RectFlatTotal

/-!
# From the full-cover trace to the quadratic coefficient of the tree action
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
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
variable {X Y : ℕ} {α : ℝ} (p : g.Repeats N X) (q : f.Repeats M Y)
  (j : CompleteGrid g f c B α) (hc : 0 < c)
open Finset
variable (s : Assignment D γ J K)
include p q j hc

theorem local_control (s : Assignment D γ J K) :
    ∑ i, ∑ j, componentSq A a x i j ≤
      6*K * ∑ t ∈ hood 0,
        D.value (root (project N M T (root x + (0,t)))) (lifted A a) := by
  have r := cover_control (A := A) a (root x).1 (root x).2.1 (root x).2.2 s
  change (∑ i, ∑ j, componentSq A a (project N M T (root x)) i j) ≤
    6*K * ∑ t ∈ hood (root x), D.value ((root x).1,t) (lifted A a) at r
  rw [root_projects,hood_translate (root x) (fun v => D.value v (lifted A a))] at r
  exact r.trans_eq (congrArg (6*K * ·) (sum_congr rfl fun t _ =>
    value_lift _ a p q j hc))

include s
theorem colour_control :
    colourTotal A a ≤ 1350*K * ∑ x : Vert N M T, D.value (root x) (lifted A a) := by
  refine (sum_le_sum (s := Finset.univ)
    (fun x _ => local_control (A := A) x a p q j hc s)).trans_eq ?_
  rw [← Finset.mul_sum,hood_sum (fun x : Vert N M T => D.value (root x) (lifted A a))]
  ring

include h in
theorem action_trace : Linearized.energy A ≤ 675/2*K * leading D A := by
  have r := sum_le_sum (s := Finset.univ) (fun a _ => colour_control (A := A) a p q j hc s)
  rw [total_four h,← Finset.mul_sum] at r
  unfold leading
  linarith only [r]

end KSVacuum.Haar.Forest.Rect.TreeChart
