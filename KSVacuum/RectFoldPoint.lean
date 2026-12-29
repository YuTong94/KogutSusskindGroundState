import KSVacuum.RectFoldAxis

/-!
# Three independent folds and their induced link transports
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Folding

variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable {G : Type} [Group G] (U : Edge N M T → G) (j : Fin 3)

def point (r : ℕ) (x y : Vert N M T) : Vert N M T :=
  (axis r x.1 y.1,axis r x.2.1 y.2.1,axis r x.2.2 y.2.2)

def length (r : ℕ) (x y : Vert N M T) (i : Fin 3) :=
  ![slope r x.1 y.1,slope r x.2.1 y.2.1,slope r x.2.2 y.2.2] i

theorem point_step :
    point r x (y+step i) = shiftAt (point r x y) i (length r x y i) := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [move_x]
    simp [point,length,step,axis_step]
  · rw [move_y]
    simp [point,length,step,axis_step]
  rw [move_t]
  simp [point,length,step,axis_step]

theorem transverse (h : i ≠ j) :
    length r x (y+step i) j = length r x y j := by
  fin_cases i <;> fin_cases j <;> simp_all [length,step]

variable [NeZero N] [NeZero M] [NeZero T]

theorem length_small : (length r x y i).natAbs ≤ 1 := by
  fin_cases i <;> exact slope_small _ _ _

theorem point_range : Near (4*r) x (point r x y) :=
  ⟨axis_range ..,axis_range ..,axis_range ..⟩

theorem point_local (h : Near r x y) : point r x y = y :=
  Prod.ext (axis_local h.east) (Prod.ext (axis_local h.north) (axis_local h.time))

theorem length_local (h : Near r x y) : length (r+1) x y i = 1 := by
  fin_cases i
  · exact slope_local h.east
  · exact slope_local h.north
  exact slope_local h.time

def links (x : Vert N M T) (r : ℕ) (e : Edge N M T) :=
  walk U (point r x e.1) e.2 (length r x e.1 e.2)

theorem agrees : Agree x r U (links U x (r+1)) := by
  rintro ⟨y,i⟩ h
  change Near r x y at h
  change _ = walk U (point (r+1) x y) i (length (r+1) x y i)
  rw [length_local _ h,point_local (h.mono (Nat.le_succ _)),walk_one]

end KSVacuum.Haar.Forest.Rect.Folding
