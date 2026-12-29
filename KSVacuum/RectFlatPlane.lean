import KSVacuum.RectFlatObserved

/-!
# Cell trace sums on one plane in the physical time convention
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

def byTime : (ZMod T × ZMod N × ZMod M) ≃ Vert N M T where
  toFun u := (u.2.1,u.2.2,u.1)
  invFun x := (x.2.2,x.1,x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem plane_order (F : Vert N M T → ℝ) :
    (∑ x, F x) = ∑ t, ∑ u, ∑ v, F (u,v,t) := by
  rw [← Equiv.sum_comp byTime F,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

include tr

theorem at_vertex (u : ZMod N) (v : ZMod M) (t : ZMod T) :
    ∑ i, ∑ j, componentSq A a (u,v,t) i j ≤
      6*C * ∑ z ∈ neighbors (u,v), D.assigned h q (data A a) z (-(ZMod.finEquiv T).symm t) := by
  have h := ordered_control (A := A) a t.val u.val v.val D h q tr
  rw [← map_intCast (ZMod.finEquiv T).symm] at h
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using h

theorem at_plane (t : ZMod T) (hc : 0 < c) (b : 0 ≤ C) :
    ∑ u, ∑ v, ∑ i, ∑ j, componentSq A a (u,v,t) i j ≤
      6*C * (256 * ∑ z, D.assigned h q (data A a) z (-(ZMod.finEquiv T).symm t)) := by
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ =>
    at_vertex (A := A) a D h q tr u v t).trans ?_
  simp only [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_neighbors _ fun _ => D.nonneg h q _ _ _ hc) (by positivity)

end KSVacuum.Haar.Forest.Rect.Linearized
