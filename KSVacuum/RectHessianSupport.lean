import KSVacuum.RectHessianRoot

/-!
# Exact support after radius truncation in the compressed parent metric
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

def cutoff (k L : ℕ) := (L-10)*k

theorem short_radius {k L d : ℕ} (u : d < cutoff k L) (p : 0 < k) : d/k + 10 < L := by
  have w : d/k < L-10 := (Nat.div_lt_iff_lt_mul p).mpr u
  generalize d / k = a at w ⊢
  omega

theorem near_action {y z : P.Scalar → ℝ}
    (hV : Agree (P.parentCell x) L V W)
    (hy : ∀ e : P.Scalar, P.siteDist (P.parentCell x) e < L → y e = z e) :
    P.rootAction w (nearPart A (cutoff k L)) V x y =
      P.rootAction w (nearPart A (cutoff k L)) W x z := by
  unfold rootAction evaluate
  refine tsum_congr fun I => ?_
  by_cases h : reach (root x) I < cutoff k L
  · have e := short_radius h (by have := P.east.large; omega)
    rw [contribution,contribution,monomial,monomial]
    refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
    unfold Series.component
    rw [root_projects]
    refine congrFun (chi_local _ _ _ P w (Series.within (root x) I i) (hV.mono e.le) ?_) _
    intro f h
    funext a
    apply hy (f,a)
    have l : P.siteDist (P.parentCell x) (f,a) ≤ reach (root x) I/k + 6 :=
      (torus_iff _ _).mpr h
    omega
  simp [contribution,nearPart,h]

theorem short_unchanged {y z : P.Scalar → ℝ} (t : L ≤ P.siteDist (P.parentCell x) (j i))
    (a : ∀ b, b ≠ j i → y b = z b) :
    P.rootAction w (nearPart A (cutoff k L)) V x y =
      P.rootAction w (nearPart A (cutoff k L)) V x z :=
  P.near_action x w L (fun _ _ => rfl) fun e l => a _ (by rintro rfl; omega)

end KSVacuum.Haar.Forest.Rect.Mesh
