import KSVacuum.RectTreeSupport

/-!
# Adjacent plaquette exchanges staying within a specified signed strip
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas
variable {k n m l r N M T : ℕ}
  (U : Edge N M T → GroupQ) (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
variable {V W : Edge N M T → GroupQ}
variable (j : Fin 3) {δ : ℝ}
open Folding

def strip (d : ℤ) :=
  dist (walk U x j d * U (shiftAt x j d,i)) (U (x,i) * walk U (x+step i) j d)

theorem strip_append (a b : ℤ) :
    strip U x i j (a+b) ≤ strip U x i j a + strip U (shiftAt x j a) i j b := by
  rw [strip,strip,strip,← walk_join,← walk_join U (x+step i),← shift_sum,
    add_comm (dist _ _),mul_assoc]
  refine (dist_triangle _ (walk U x j a * (U (shiftAt x j a,i) *
    walk U (shiftAt x j a + step i) j b)) _).trans (add_le_add ?_ ?_)
  · rw [shift_left]
  rw [← mul_assoc,← mul_assoc,← shift_one (shiftAt x j a),shift_swap _ j a 1 i,
    shift_one,shift_right]

theorem strip_positive (r : ℕ)
    (h : ∀ a : ℤ, 0 ≤ a → a < r → face U (shiftAt x j a) j i ≤ δ) :
    strip U x i j r ≤ r * δ := by
  induction r with
  | zero => simp [strip]
  | succ r ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul]
    refine (strip_append ..).trans (add_le_add (ih fun a b p => h a b (by omega)) ?_)
    simpa only [strip,walk_one,shift_one,face] using h r (by omega) (by omega)

theorem strip_signed (d : ℤ)
    (h : ∀ a : ℤ, a.natAbs ≤ d.natAbs → face U (shiftAt x j a) j i ≤ δ) :
    strip U x i j d ≤ d.natAbs * δ := by
  rcases le_total 0 d with p|p
  · rw [show d = ((d.natAbs:ℕ):ℤ) by omega,Int.natAbs_natCast]
    exact strip_positive _ _ _ _ _ fun a l b => h _ (by omega)
  have t := strip_positive U (shiftAt x j d) i j d.natAbs (δ := δ)
    (fun a l b => by rw [shift_sum]; exact h _ (by omega))
  have e (y) : strip U y i j d = error U y j i d 1 := by simp [strip,error,walk_one]
  rw [e,show d = -((d.natAbs:ℕ):ℤ) by omega,error_reverse]
  simp only [Int.natAbs_neg,Int.natAbs_natCast,error,walk_one,shift_one]
  rw [show -((d.natAbs:ℕ):ℤ) = d by omega]
  exact t

end KSVacuum.Haar.Forest.Rect.TreeChart
