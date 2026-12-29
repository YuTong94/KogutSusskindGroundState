import KSVacuum.RectFlatPlane

/-!
# Global trace on three real colours with explicit multiplicity
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Folding
variable {k n m l r N M T : ℕ}
variable {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (x : Vert N M T) (i j : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
variable (a : Fin 3) (τ u v : ℤ)
open Finset
variable {d X Y L : ℕ} [NeZero X] [NeZero Y] [NeZero L] {c C B α : ℝ}
  {g f : AxisMap d} (D : Columns g f T N M X Y c) (h : X ∣ L) (q : Y ∣ L)
  (tr : FaceBounds D h q C)

def colourTotal (A : Edge N M T → ℍ) (a : Fin 3) :=
  ∑ x, ∑ i, ∑ j, componentSq A a x i j

def quad (A : Edge N M T → ℍ) :=
  ∑ a, ∑ t, ∑ z, D.assigned h q (data A a) z t

include tr in
theorem colour_trace (hc : 0 < c) (b : 0 ≤ C) :
    colourTotal A a ≤ 1536*C * ∑ t, ∑ z, D.assigned h q (data A a) z t := by
  rw [colourTotal,plane_order]
  refine (sum_le_sum fun t _ => at_plane (A := A) a D h q tr t hc b).trans_eq ?_
  have e := time_order (T := T) (fun d => ∑ z, D.assigned h q (data A a) z d)
  rw [← Finset.mul_sum,← Finset.mul_sum,e]
  ring

theorem total_four (p : Tangent U A) : ∑ a, colourTotal A a = 4 * energy A := by
  unfold colourTotal energy
  rw [Finset.sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm,Finset.mul_sum]
  exact sum_congr rfl fun j _ => p.colours x i j

include tr in
theorem trace_sum (p : Tangent U A) (hc : 0 < c) (b : 0 ≤ C) :
    energy A ≤ 384*C * quad D h q A := by
  have e := sum_le_sum (s := Finset.univ)
    (fun a _ => colour_trace (A := A) a D h q tr hc b)
  rw [total_four p,← Finset.mul_sum] at e
  unfold quad
  linarith only [e]

end KSVacuum.Haar.Forest.Rect.Linearized
