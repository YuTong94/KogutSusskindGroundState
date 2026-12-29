import KSVacuum.CoverKernelEntry
import KSVacuum.RectHessianClassical

/-!
# Lifting every physical coefficient including the cell form and all corrections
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

variable (w : Mesh.Window k) (V : Edge n m l → GroupQ)
    {δ : ℝ} (h : 0 < δ) (p : δ < w.core)

open Energy.Flow
variable {g f : Uneven.AxisMap d} {γ c J K : ℝ} {Y : Responses g f c}
    {H : Entries} {u : P.Scalar → ℝ}
    (q : Jets.Bounds w 2 C) (b : Rect.Curvature V w.parent)
    (a : 0 < α) (s : Series.Admissible H α R) (e : ‖u‖ < δ)
    (t : Assignment Y γ J K) (y : 0 < γ)


def higherBudget (C α R : ℝ) := ∑ i ∈ Icc 3 10, costOn w h p i C α R

def correctionBudget (C α R z : ℝ) :=
  ∑ j ∈ Icc 1 4, |z^(j-1)| * ∑ i ∈ Icc 2 (10-2*j), costOn w h p i C α R

def classicalBudget (C α R γ J σ : ℝ) :=
  costOn w h p 2 C γ (3*exp γ*J) + |σ| * higherBudget w h p C α R

def higherTower (H : Entries) : Tower P.Scalar := fun r x =>
  ∑ i ∈ Icc 3 10, tiledAction P w V h p (H 0 i) (r+1) x

def correctionTower (H : Entries) (z : ℝ) : Tower P.Scalar := fun r x =>
  ∑ j ∈ Icc 1 4, z^(j-1) * ∑ i ∈ Icc 2 (10-2*j), tiledAction P w V h p (H j i) (r+1) x

def classicalTower (Y : Responses g f c) (H : Entries) (σ : ℝ) : Tower P.Scalar := fun r x =>
  tiledAction P w V h p (Series.tensor Y) (r+1) x + σ * higherTower P w V h p H r x

def listRate (k : ℕ) (α γ : ℝ) := min (rate k α) (rate k γ)

theorem listRate_pos (p : 0 < k) (a : 0 < α) (y : 0 < γ) : 0 < listRate k α γ :=
  lt_min (rate_pos a p) (rate_pos y p)

include q b a s e

theorem higher_realized :
    Realized (Sheets.grid P.location) (rate k α) (higherBudget w h p C α R) u
      (fun x => higher H (P.fields w V (P.bundle x))) (higherTower P w V h p H) := by
  have z := rate_pos a (show 0 < k by have := P.east.large; omega)
  apply Realized.sum (Icc 3 10) z.le (b:=fun i => costOn w h p i C α R)
    (F:=fun i => actionOn P w V (H 0 i))
    (S:=fun i r => tiledAction P w V h p (H 0 i) (r+1))
  intro i hi
  obtain ⟨l,r⟩ := mem_Icc.mp hi
  exact action_realized P w V h p q b a
    (s 0 i (by unfold KSVacuum.Local.Listed; omega) (by simp; omega)) e

theorem corrections_realized (z : ℝ) :
    Realized (Sheets.grid P.location) (rate k α) (correctionBudget w h p C α R z) u
      (fun x => corrections H z (P.fields w V (P.bundle x))) (correctionTower P w V h p H z) := by
  have d := rate_pos a (show 0 < k by have := P.east.large; omega)
  apply Realized.sum (Icc 1 4) d.le
    (b:=fun j => |z^(j-1)| * ∑ i ∈ Icc 2 (10-2*j), costOn w h p i C α R)
    (F:=fun j x => z^(j-1) * ∑ i ∈ Icc 2 (10-2*j), actionOn P w V (H j i) x)
    (S:=fun j r x => z^(j-1) * ∑ i ∈ Icc 2 (10-2*j), tiledAction P w V h p (H j i) (r+1) x)
  intro j hj
  obtain ⟨l,r⟩ := mem_Icc.mp hj
  have z₀ := Realized.sum (Icc 2 (10-2*j)) d.le
    (G:=Sheets.grid P.location) (u:=u)
    (b:=fun i => costOn w h p i C α R)
    (F:=fun i => actionOn P w V (H j i))
    (S:=fun i r => tiledAction P w V h p (H j i) (r+1)) (by
      intro i hi
      obtain ⟨p₀,p₁⟩ := mem_Icc.mp hi
      exact action_realized P w V h p q b a
        (s j i (by unfold KSVacuum.Local.Listed; omega) (by simp; omega)) e)
  exact z₀.scale (z^(j-1))

include t y
theorem classical_realized (σ : ℝ) :
    Realized (Sheets.grid P.location) (listRate k α γ)
      (classicalBudget w h p C α R γ J σ) u
      (P.classical w Y H σ V) (classicalTower P w V h p Y H σ) := by
  have r := (listRate_pos (show 0 < k by have := P.east.large; omega) a y).le
  have v := (action_realized P w V h p q b y (Series.tensor_bound t y) e).lower r
    (min_le_right _ _)
  have l := (higher_realized P w V h p q b a s e).lower r (min_le_left _ _)
  have z : P.classical w Y H σ V = fun x => actionOn P w V (Series.tensor Y) x +
      σ * higher H (P.fields w V (P.bundle x)) := by
    funext x
    rw [actionOn,Series.tensor_term t y]
    rfl
  rw [z]
  exact v.add (l.scale σ)

end Physical

end KSVacuum.Hessian.Cover
