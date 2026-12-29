import KSVacuum.RectHessianTail

/-!
# Arbitrary derivative labels and exterior changes at a fixed lifted root
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {d : ℕ} {α C J R : ℝ} {A : Coefficient d}
  (w : Window k) (q : Bounds w r C)
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  (b : Curvature V w.parent) (h : ‖u‖ ≤ w.core)
  (s : Controlled A α J) (p : 0 < α) (c : 0 ≤ J)
variable (j : Fin r → P.Scalar) (i : Fin r) (L : ℕ)

def labelRadius (v : Vert n m l) (j : Fin r → P.Scalar) :=
  Finset.univ.sup (fun i => P.siteDist v (j i))

theorem radius_member : P.siteDist v (j i) ≤ P.labelRadius v j :=
  Finset.le_sup (f := fun i => P.siteDist v (j i)) (mem_univ i)

include b h s p c q

theorem labeled_bound [NeZero r] :
    |entry (P.rootAction w A V x) u j| ≤ rootCost k r d α C J *
      Real.exp (-(16*α)*P.labelRadius (P.parentCell x) j) := by
  let L := P.labelRadius (P.parentCell x) j
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => P.siteDist (P.parentCell x) (j i))
  have t : entry (P.rootAction w (nearPart A (cutoff k L)) V x) u j = 0 :=
    entry_zero j (P.root_smooth x w q b h (s.near _) p c) i
      (fun _ _ => P.short_unchanged x w j i L e.le)
  rw [P.entry_parts x w q b h s p c j L,t,zero_add]
  exact P.tail_entry x w q b h s p c j L

theorem root_exterior (b' : Curvature W w.parent) (e : Agree (P.parentCell x) L V W) :
    |entry (P.rootAction w A V x) u j - entry (P.rootAction w A W x) u j| ≤
      2 * rootCost k r d α C J * Real.exp (-(16*α)*L) := by
  have a : P.rootAction w (nearPart A (cutoff k L)) V x =
      P.rootAction w (nearPart A (cutoff k L)) W x := by
    funext y
    exact P.near_action x w L e (fun _ _ => rfl)
  rw [P.entry_parts x w q b h s p c j L,P.entry_parts x w q b' h s p c j L,a,
    add_sub_add_left_eq_sub,mul_assoc,two_mul]
  exact (abs_sub _ _).trans (add_le_add (P.tail_entry x w q b h s p c j L)
    (P.tail_entry x w q b' h s p c j L))

end KSVacuum.Haar.Forest.Rect.Mesh
