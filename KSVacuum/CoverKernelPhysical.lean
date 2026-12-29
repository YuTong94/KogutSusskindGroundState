import KSVacuum.RectTensorSum

/-!
# Exact projection of lifted ordered walks and the physical cutoff monomials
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
variable {N M T k d r : ℕ} {α C D R : ℝ}


abbrev Site := Vert 0 0 0
abbrev Link := Edge 0 0 0

/-- Reduction of genuine integer coordinates to a chosen period. -/
def reduce (N M T : ℕ) (x : Site) : Vert N M T :=
  (x.1.valMinAbs,x.2.1.valMinAbs,x.2.2.valMinAbs)

def edge (N M T : ℕ) (e : Link) : Edge N M T := (reduce N M T e.1,e.2)

def periodic {G : Type} (U : Edge N M T → G) (e : Link) := U (edge N M T e)

theorem signed_add (x : ZMod 0) (a : ℤ) :
    (x + (Int.cast (R := ZMod 0) a)).valMinAbs = x.valMinAbs + a := rfl

theorem reduce_root (v : Energy.Lattice) :
    reduce N M T (project 0 0 0 v) = project N M T v := rfl

theorem reduce_move (x : Site) (i : Fin 3) (a : ℤ) :
    reduce N M T (shiftAt x i a) = shiftAt (reduce N M T x) i a := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [move_x,move_x]
    simp only [reduce,signed_add,Int.cast_add]
  · rw [move_y,move_y]
    simp only [reduce,signed_add,Int.cast_add]
  rw [move_t,move_t]
  simp only [reduce,signed_add,Int.cast_add]

section
variable {G : Type} [Group G] (U : Edge N M T → G)
    (x : Site) (i : Fin 3)

theorem segment_eq (j : ℕ) :
    Rect.segment (periodic U) x i j = Rect.segment U (reduce N M T x) i j := by
  induction j generalizing x with
  | zero => rfl
  | succ j h =>
    rw [Rect.segment,Rect.segment,h,← shift_one,reduce_move,shift_one]
    rfl

theorem walk_eq (a : ℤ) : walk (periodic U) x i a = walk U (reduce N M T x) i a := by
  cases a with
  | ofNat j => exact segment_eq U x i j
  | negSucc j => rw [walk,walk,segment_eq,reduce_move]

end

theorem ordered_eq (U : Edge N M T → GroupQ) (x : Site) (z : Fin 3 → ℤ) :
    ordered x z (periodic U) = ordered (reduce N M T x) z U := by
  simp only [ordered,Rect.connector,offsetAt,walk_eq,reduce_move]

theorem loop_eq (U : Edge N M T → GroupQ) (x : Site) (z : Fin 3 → ℤ) (i : Fin 3) :
    loop (periodic U) x z i = loop U (reduce N M T x) z i := by
  rw [loop,loop,ordered_eq,ordered_eq]
  simp only [periodic,edge,arrive,offsetAt,reduce_move]

theorem component_eq (U : Edge N M T → GroupQ) (v : Energy.Lattice) (s : Slot) :
    component v (periodic U) s = component v U s := by
  rw [component,component,chi,chi,loop_eq,reduce_root]

theorem contribution_eq (U : Edge N M T → GroupQ) (P : Coefficient d)
    (v : Energy.Lattice) (s : Slots d) :
    contribution P v (periodic U) s = contribution P v U s := by
  simp only [contribution,monomial,component_eq]

theorem contribution_local (P : Coefficient d) (v : Energy.Lattice) (s : Slots d)
    {U V : Link → GroupQ} (h : Agree (project 0 0 0 v) (reach v s) U V) :
    contribution P v U s = contribution P v V s := by
  rw [contribution,contribution,monomial,monomial]
  refine congrArg (P v s * ·) (prod_congr rfl fun i _ => ?_)
  rw [component,component,chi,chi,loop_inside _ _ _ (within v s i) h]

end Physical

end KSVacuum.Hessian.Cover
