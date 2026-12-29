import KSVacuum.CoverKernelShort
import KSVacuum.CoverKernelRealized

/-!
# Lifted Hessian budgets for finite sums of the actual density factors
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


theorem pinned_sum {I : Type} [Fintype I] [DecidableEq I] (i : I) (f : I → ℝ) :
    (∑ j : Fin 2 → I, if j 1 = i then f (j 0) else 0) = ∑ k, f k := by
  rw [← (finTwoArrowEquiv I).symm.sum_comp (fun j => if j 1 = i then f (j 0) else 0),
    Fintype.sum_prod_type]
  change (∑ k, ∑ b, if b = i then f k else 0) = _
  simp

def shellCost (k : ℕ) (α : ℝ) := Hessian.price (Mesh.multiplicity k * 8) (2*α) 3

def densityCost (k : ℕ) (α B R : ℝ) := B * exp (20*α) * R * shellCost k α

theorem shell_bound (a : 0 < α) (i : P.Scalar) :
    ∑ j, exp (-α*P.scalarGrid.d i j) ≤ shellCost k α := by
  have t := (P.volume 1).2.shell (by positivity) (show 0 < 2*α by positivity) i
  rw [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at t
  exact t

theorem local_sum (v : Vert n m l) (h : P.Short v w 2 B F) (a : 0 < α)
    (b : Rect.Curvature V w.parent) (e : ‖u‖ ≤ w.core) (i : P.Scalar) :
    (∑ j : Fin 2 → P.Scalar, charge P.location α (fun l => placedAt P v (j l))
      (entry (F V) u j) i) ≤
      B * exp (20*α) * exp (-α*P.siteDist v i) * shellCost k α := by
  refine (sum_le_sum (fun j _ => short_charge h a b e i j)).trans ?_
  have p := pinned_sum i (fun t => B * exp (20*α) * exp (-α*P.siteDist v i) *
    exp (-α*P.scalarGrid.d i t))
  refine le_trans (le_of_eq (Eq.trans ?_ p)) ?_
  · exact sum_congr rfl fun j _ => conditional_eq Iff.rfl _
  rw [← mul_sum]
  have := h.nonneg
  exact mul_le_mul_of_nonneg_left (shell_bound P a i) (by positivity)

variable {S : Type} [Fintype S] (z : S → Vert n m l)
    (H : S → (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ)

def densityTower (V : Edge n m l → GroupQ) : Tower P.Scalar :=
  fun r => repeated (r+1) (fun t => placedAt P (z t)) (fun t => H t V)

theorem density_realized (h : ∀ t, P.Short (z t) w 2 B (H t)) (a : 0 < α)
    (b : Rect.Curvature V w.parent) (e : ‖u‖ ≤ w.core) (l : 0 ≤ B) (q : 0 ≤ R)
    (p : ∀ i, ∑ t, exp (-α * P.siteDist (z t) i) ≤ R) :
    Realized (Sheets.grid P.location) α (densityCost k α B R) u
      (fun y => ∑ t, H t V y) (densityTower P z H V) := by
  let f := fun t => placedAt P (z t)
  let g := fun t => H t V
  have r (t : S) : ContDiffAt ℝ 2 (g t) (sample (f t) u) := (h t).smooth b e
  have s : 0 ≤ shellCost k α :=
    Hessian.price_nonneg (by positivity) (by positivity) _
  refine ⟨ContDiffAt.sum fun i _ => (h i).smooth b e,fun t => repeated_smooth r (t+1),
    hessian f g u,hessian_rows a.le (by unfold densityCost; positivity) ?_,
    hessian_invariant _ _ _,hessian_periodic r,fun t => tiled_hessian (t+1) r⟩
  intro i
  refine (sum_le_sum (fun t _ => local_sum P (z t) (h t) a b e i)).trans ?_
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p i) (by positivity)) s

end Physical

end KSVacuum.Hessian.Cover
