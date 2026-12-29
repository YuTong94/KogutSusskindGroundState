import KSVacuum.CoverKernelRadii
import KSVacuum.CoverKernelPrice
import KSVacuum.RectHessianDensity

/-!
# Actual short-range density factors charged against lifted free variables
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Physical
open KSVacuum.Haar KSVacuum.Haar.Forest KSVacuum.Haar.Forest.Rect
open TreeChart TreeChart.Series
open KSVacuum.Uneven.Slab.Elliptic.Exhaustion
open Energy (Lattice)
open Sheets
variable {N M T k d r : ℕ} {α C D R : ℝ}

variable {n m l : ℕ} (P : Mesh k N M T n m l)

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

open Coordinates
variable {w : Mesh.Window k} {B : ℝ} {V : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
variable {F : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}


def central (v : Vert n m l) : Sheet := (v.1.valMinAbs,v.2.1.valMinAbs,v.2.2.valMinAbs)

def placedAt (v : Vert n m l) (i : P.Scalar) : Lift P.Scalar :=
  (i,level (central v).1 (P.location i).1,level (central v).2.1 (P.location i).2.1,
     level (central v).2.2 (P.location i).2.2)

theorem placed_distance (v : Vert n m l) (i : P.Scalar) :
    Sheets.lattice.dist (Sheets.point P.location (placedAt P v i)) (central v) ≤ P.siteDist v i := by
  have h : Rect.Near (P.siteDist v i) v (P.location i) := (Mesh.torus_iff _ _).mp le_rfl
  have t : Rect.Near (P.siteDist v i) (reduced n m l (central v)) (P.location i) := by
    simpa only [central,reduced,ZMod.coe_valMinAbs] using h
  exact max_le (level_dist _ _ t.east) (max_le (level_dist _ _ t.north) (level_dist _ _ t.time))

theorem placed_pair (v : Vert n m l) (i j : P.Scalar) :
    (Sheets.grid P.location).dist (placedAt P v i) (placedAt P v j) ≤
      P.siteDist v i + P.siteDist v j := by
  have t := Sheets.lattice.triangle (Sheets.point P.location (placedAt P v i)) (central v)
    (Sheets.point P.location (placedAt P v j))
  rw [Sheets.lattice.sym (central v) _] at t
  exact t.trans (Nat.add_le_add (placed_distance P v i) (placed_distance P v j))

variable {P} {v : Vert n m l}
variable (h : P.Short v w 2 B F) (a : 0 < α) (b : Rect.Curvature V w.parent)
    (e : ‖u‖ ≤ w.core)
include h a b e

theorem short_charge (i : P.Scalar) (j : Fin 2 → P.Scalar) :
    charge P.location α (fun l => placedAt P v (j l)) (entry (F V) u j) i ≤
      if j 1 = i then B * exp (20*α) * exp (-α*P.siteDist v i) *
        exp (-α*P.scalarGrid.d i (j 0)) else 0 := by
  have z := h.nonneg
  unfold charge
  by_cases t : j 1 = i
  · subst i
    rw [ite_eq_left (show (placedAt P v (j 1)).1 = j 1 from rfl),ite_eq_left rfl]
    by_cases r : 4 < P.labelRadius v j
    · rw [h.vanish b e j r,abs_zero,mul_zero]
      positivity
    have s := (P.radius_member v j 1).trans (le_of_not_gt r)
    have y := (P.radius_member v j 0).trans (le_of_not_gt r)
    have p := Nat.add_le_add s y
    have l : (Sheets.grid P.location).d (placedAt P v (j 1)) (placedAt P v (j 0)) ≤ 8 := by
      rw [Grid.d]
      exact_mod_cast (placed_pair P v (j 1) (j 0)).trans p
    have q : P.scalarGrid.d (j 1) (j 0) ≤ 8 := by
      rw [Grid.d]
      exact_mod_cast (P.triangle v (j 1) (j 0)).trans p
    have d : (P.siteDist v (j 1):ℝ) ≤ 4 := by exact_mod_cast s
    refine (mul_le_mul_of_nonneg_left ((entry_le j).trans (h.bound b e)) (exp_pos _).le).trans ?_
    rw [mul_comm _ B,mul_assoc,mul_assoc,← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left _ z
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left l a.le,mul_le_mul_of_nonneg_left q a.le,
      mul_le_mul_of_nonneg_left d a.le]
  rw [ite_eq_right (show (placedAt P v (j 1)).1 ≠ i from t),ite_eq_right t]

end Physical

end KSVacuum.Hessian.Cover
