import KSVacuum.RectFillBlock

/-!
# Face crossings and local coordinates on half-open child cells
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

def within : ℕ := ![P.east.coord x.1,P.north.coord x.2.1,P.time.coord x.2.2] i

def Crosses := ¬ P.within x i + 1 < P.span (P.parentCell x) i

theorem within_stable (h : i ≠ j) : P.within (x+step i) j = P.within x j := by
  fin_cases i <;> fin_cases j <;> simp_all [within,step]

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

omit [NeZero N] [NeZero M] [NeZero T] in
theorem within_lt : P.within x i < P.span (P.parentCell x) i := by
  fin_cases i
  · exact P.east.below _
  · exact P.north.below _
  exact P.time.below _

omit [NeZero N] [NeZero M] [NeZero T] in
theorem within_max : P.within x i ≤ k := by
  have := P.within_lt x i
  have := (P.span_bounds (P.parentCell x) i).2
  omega

theorem stay (h : ¬P.Crosses x i) :
    P.parentCell (x+step i) = P.parentCell x ∧
    P.within (x+step i) i = P.within x i + 1 := by
  replace h := not_not.mp h
  fin_cases i
  · have q := P.east.forward x.1 h
    simp [parentCell,step,within,q]
  · have q := P.north.forward x.2.1 h
    simp [parentCell,step,within,q]
  have q := P.time.forward x.2.2 h
  simp [parentCell,step,within,q]

theorem leave (h : P.Crosses x i) :
    P.parentCell (x+step i) = P.parentCell x + step i ∧
    P.within (x+step i) i = 0 := by
  fin_cases i
  · have q := P.east.across x.1 h
    simp [parentCell,step,within,q]
  · have q := P.north.across x.2.1 h
    simp [parentCell,step,within,q]
  have q := P.time.across x.2.2 h
  simp [parentCell,step,within,q]

theorem transverse (h : i ≠ j) :
    P.Crosses (x+step i) j ↔ P.Crosses x j := by
  rw [Crosses,Crosses,P.within_stable x i j h]
  by_cases u : P.Crosses x i
  · rw [(P.leave x i u).1,P.span_stable i j _ h]
  rw [(P.stay x i u).1]

end Mesh

end KSVacuum.Haar.Forest.Rect
