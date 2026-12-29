import KSVacuum.CoverKernelBinding
import KSVacuum.CoverKernelParents

/-!
# Actual lifted free scalars with bounded multiplicity and range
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


abbrev Vars (P : Mesh k N M T n m l) (e : Link) :=
  {i : P.Scalar // Rect.Near 5 (P.parentCell (reduce N M T e.1)) (P.location i)}

def free (P : Mesh k N M T n m l) (e : Link) (i : Vars P e) :=
  nearLift P e.1 i.1

theorem free_dist (e : Link) (i : Vars P e) :
    Sheets.lattice.dist (Sheets.point P.location (free P e i)) (parent P e.1) ≤ 5 :=
  nearLift_dist P e.1 i.1 i.property

theorem cube_of_le {x y : Sheet} (h : Sheets.lattice.dist x y ≤ r) : x-y ∈ cube r := by
  change max (x.1-y.1).natAbs (max (x.2.1-y.2.1).natAbs (x.2.2-y.2.2).natAbs) ≤ r at h
  simp only [cube,mem_product,mem_Icc,Prod.fst_sub,Prod.snd_sub]
  omega

def varCost (k : ℕ) := 8*(1+5:ℝ)^3 * Mesh.multiplicity k

theorem count_vars (e : Link) : (Fintype.card (Vars P e) : ℝ) ≤ varCost k := by
  let g (i : Vars P e) : ↥(cube 5) × Fin (Mesh.multiplicity k) :=
    (⟨_,cube_of_le (free_dist P e i)⟩,P.code i.1)
  have j : Function.Injective g := by
    intro i l h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    have q : Sheets.point P.location (free P e i) - parent P e.1 =
        Sheets.point P.location (free P e l) - parent P e.1 := congrArg Subtype.val a
    have t : free P e i = free P e l :=
      encoding _ _ P.location_injective (Prod.ext (sub_left_inj.mp q) b)
    exact Subtype.ext (congrArg Prod.fst t)
  have u := Fintype.card_le_of_injective g j
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at u
  have t : (Fintype.card (Vars P e) : ℝ) ≤ ↑((cube 5).card * Mesh.multiplicity k) :=
    Nat.cast_le.mpr u
  rw [Nat.cast_mul] at t
  refine t.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  simpa only [Nat.cast_ofNat] using count_cube 5

theorem source_dist (x : Site) (r : ℕ) (i : Inputs (Vars P) x r) :
    Sheets.lattice.dist (Sheets.point P.location (source (free P) x r i)) (parent P x) ≤ r/k+6 := by
  have h := Sheets.lattice.triangle (Sheets.point P.location (free P i.1.loc i.2)) (parent P i.1.loc.1)
    (parent P x)
  refine h.trans ?_
  have u := free_dist P i.1.loc i.2
  have q := parent_distance P i.1.near
  omega

end Physical

end KSVacuum.Hessian.Cover
