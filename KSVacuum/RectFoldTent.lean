import KSVacuum.RectLocalReference

/-!
# A periodic folding of a lifted interval with slopes at most one
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Folding

variable {k n m l r t R N M T : ℕ} {x y : ZMod N} {a : ℤ}

def tent (r : ℕ) (a : ℤ) := max 0 (min a (2*r-a))
def fold (N r : ℕ) (a : ℤ) := tent r a - tent r (N-a)

theorem fold_bound (N r : ℕ) (a : ℤ) : (fold N r a).natAbs ≤ r := by
  unfold fold tent
  omega

theorem fold_origin (N r : ℕ) (h : 4*r < N) : fold N r 0 = 0 := by
  unfold fold tent
  omega

theorem fold_wind (N r : ℕ) (h : 4*r < N) : fold N r N = 0 := by
  unfold fold tent
  omega

theorem fold_step (h : 4*r < N) (a : ℤ) :
    (fold N r (a+1) - fold N r a).natAbs ≤ 1 := by
  unfold fold tent
  omega

theorem fold_local [NeZero N] (h : 4*r < N) (q : a.natAbs ≤ r) :
    fold N r ((a:ZMod N).val) = a := by
  rw [ZMod.val_intCast]
  by_cases e : 0 ≤ a
  · rw [Int.emod_eq_of_lt e (by omega)]
    unfold fold tent
    omega
  rw [← Int.add_emod_right a N,Int.emod_eq_of_lt (by omega) (by omega)]
  unfold fold tent
  omega

end KSVacuum.Haar.Forest.Rect.Folding
