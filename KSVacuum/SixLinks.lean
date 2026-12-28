import KSVacuum.RankDeterminant

/-!
# Differential on one six-link star

The slots are +x, −x, +y, −y, +time, −time. Write r for the reciprocal pitch.
-/

noncomputable section
open MeasureTheory Finset LinearMap
namespace KSVacuum.QuotientVolume.Star

abbrev Six := Fin 6 → ℝ

def connector (r : ℝ) (x : Six) : ℝ :=
  (1-r)/2 * (x 0+x 1) + (r-r^2)/2 * (x 2+x 3)

def pair (r : ℝ) (x y : ℝ) : ℝ := (r+r^2)/2 * x + (r^2-r)/2 * y

def response (r : ℝ) : Six →ₗ[ℝ] Six where
  toFun x := fun i => connector r x + ![pair r (x 0) (x 1),pair r (x 1) (x 0),
    pair r (x 2) (x 3),pair r (x 3) (x 2),r^2 * x 4,r^2 * x 5] i
  map_add' x y := by
    funext i
    fin_cases i <;> simp [connector,pair] <;> ring
  map_smul' k x := by
    funext i
    fin_cases i <;> simp [connector,pair] <;> ring

def modes : Six →ₗ[ℝ] Six where
  toFun x := ![x 0+x 1,x 0-x 1,x 2+x 3-(x 0+x 1),x 2-x 3,x 4,x 5]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' k x := by funext i; fin_cases i <;> simp <;> ring

theorem modes_nonsingular : modes.det ≠ 0 := by
  intro h
  apply det_eq_zero_iff_ker_ne_bot.mp h
  rw [ker_eq_bot']
  intro x hx
  have a := congrFun hx 0
  have b := congrFun hx 1
  have c := congrFun hx 2
  have d := congrFun hx 3
  have e := congrFun hx 4
  have f := congrFun hx 5
  simp [modes] at a b c d e f
  funext i
  fin_cases i <;> simp <;> linarith

end KSVacuum.QuotientVolume.Star
