import KSVacuum.RectFillExtend

/-!
# Local displacements of vertices, including the reset at each crossing
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}
variable {U W : Edge N M T → GroupQ} {δ ε : ℝ}
  (x : Vert N M T) (i j : Fin 3) (a b d : ℤ)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable (B : Edge n m l → GroupQ)
namespace Mesh
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

def localAt (x : Vert N M T) (i : Fin 3) := (P.within x i : ℤ)

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem local_abs : (P.localAt x i).natAbs = P.within x i := Int.natAbs_natCast _

theorem local_arrive : arrive (P.anchor (P.parentCell x)) (P.localAt x) = x := by
  rw [arrive,offsetAt,move_t,move_y,move_x]
  simp [anchor,parentCell,localAt,within,Partition.reconstruct]

theorem local_anchor : P.localAt (P.anchor v) = 0 := by
  funext i
  fin_cases i <;> simp [localAt,within,anchor,(P.east.at_base _).2,(P.north.at_base _).2,
    (P.time.at_base _).2]

theorem local_stay (h : ¬P.Crosses x i) :
    advanceAt i (P.localAt x) 1 = P.localAt (x+step i) := by
  funext j
  by_cases w : i = j
  · subst j
    simp [advanceAt,localAt,(P.stay x i h).2]
  simp [advanceAt,Ne.symm w,localAt,P.within_stable x i j w]

theorem local_reset (h : P.Crosses x i) :
    clearAt i (advanceAt i (P.localAt x) 1) = P.localAt (x+step i) := by
  funext j
  by_cases w : i = j
  · subst j
    simp [clearAt,localAt,(P.leave x i h).2]
  simp [clearAt,advanceAt,Ne.symm w,localAt,P.within_stable x i j w]

omit [NeZero N] [NeZero M] [NeZero T] in
theorem local_length (h : P.Crosses x i) :
    advanceAt i (P.localAt x) 1 i = (P.span (P.parentCell x) i : ℤ) := by
  have b := P.within_lt x i
  unfold Crosses at h
  rw [advanceAt,Function.update_self,localAt]
  omega

omit [NeZero N] [NeZero M] [NeZero T] in
theorem local_bound :
    (advanceAt i (P.localAt x) 1 j).natAbs ≤ k+1 := by
  have := P.within_max x j
  by_cases e : i = j
  · subst j
    rw [advanceAt,Function.update_self,localAt]
    omega
  rw [advanceAt,Function.update_of_ne (Ne.symm e),local_abs]
  omega

end Mesh

end KSVacuum.Haar.Forest.Rect
