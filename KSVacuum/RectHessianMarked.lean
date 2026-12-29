import KSVacuum.RectHessianExtensive
import KSVacuum.HessianChartMarked

/-!
# The marked estimate and exterior norm with the actual distance to a changed set
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  {F H : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
variable {P} (h : P.Decays w r α B F) (p : 0 < α)
open Real

def separation (Z : Finset (Vert n m l)) (z : Z.Nonempty) (i : P.Scalar) :=
  Z.inf' z (fun v => P.siteDist v i)

variable {Z : Finset (Vert n m l)} (z : Z.Nonempty)

def Outside (Z : Finset (Vert n m l)) (V W : Edge n m l → GroupQ) :=
  ∀ e, e.1 ∉ Z → V e = W e

include h p

theorem Decays.observed (b : Curvature V w.parent) (b' : Curvature W w.parent)
    (hu : ‖u‖ ≤ w.core) (a : Fin r) (j : Fin r → P.Scalar) (e : Outside Z V W) :
    exp (α * P.separation Z z (j a)) * |entry (F V) u j - entry (F W) u j| ≤
      envelope P.scalarGrid α (2 * B * exp α) j := by
  let L := P.separation Z z (j a)
  have c := h.nonneg
  have t : |entry (F V) u j - entry (F W) u j| ≤
      2 * B * exp (-(4*α)*diameter P.scalarGrid j - α*(L-1:ℕ)) := by
    by_cases lz : L = 0
    · rw [lz,Nat.zero_sub,Nat.cast_zero,mul_zero,sub_zero,mul_assoc,two_mul]
      exact (abs_sub _ _).trans (add_le_add (h.bound b hu j) (h.bound b' hu j))
    apply h.exterior b b' hu j a (L-1)
    intro f s
    apply e
    intro fz
    have l₁ : L ≤ P.siteDist f.1 (j a) :=
      Finset.inf'_le (fun v => P.siteDist v (j a)) fz
    have l₂ := (torus_iff _ _).mpr s
    rw [Grid.sym] at l₂
    change P.siteDist f.1 (j a) ≤ L-1 at l₂
    omega
  refine le_trans (mul_le_mul_of_nonneg_left t (exp_pos _).le) ?_
  rw [envelope,mul_left_comm,mul_assoc (2*B) (exp α),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have le : (P.separation Z z (j a) : ℝ) ≤ (↑(L-1:ℕ):ℝ)+1 := by
    change (L:ℝ) ≤ _
    exact_mod_cast (show L ≤ (L-1)+1 by omega)
  linarith [mul_le_mul_of_nonneg_left le p.le]

def markedCost (k r : ℕ) (α B : ℝ) := B * pinCost r (multiplicity k * 8) (2*α) 3

theorem Decays.marked :
    Marked P.scalarGrid (2*α) (markedCost k r α B)
      (envelope (r := r) P.scalarGrid α B) ∧
      ∀ {V u}, Curvature V w.parent → ‖u‖ ≤ w.core → ∀ j : Fin r → P.Scalar,
        |entry (F V) u j| ≤ envelope P.scalarGrid α B j :=
  ⟨Coordinates.marked _ (P.volume 0).2 (by positivity) p h.nonneg _,h.bound⟩

theorem Decays.changes :
    Marked P.scalarGrid (2*α) (markedCost k r α (2 * B * exp α))
      (envelope (r := r) P.scalarGrid α (2 * B * exp α)) ∧
    ∀ {Z : Finset (Vert n m l)} (z : Z.Nonempty) {V W u}, Curvature V w.parent →
      Curvature W w.parent → ‖u‖ ≤ w.core → Outside Z V W → ∀ (a : Fin r) (j : Fin r → P.Scalar),
      exp (α * P.separation Z z (j a)) * |entry (F V) u j - entry (F W) u j| ≤
        envelope P.scalarGrid α (2 * B * exp α) j :=
  ⟨Coordinates.marked _ (P.volume 0).2 (by positivity) p (by have := h.nonneg; positivity) _,
    fun z _ _ _ b b' hu e a j => h.observed p z b b' hu a j e⟩

end KSVacuum.Haar.Forest.Rect.Mesh
