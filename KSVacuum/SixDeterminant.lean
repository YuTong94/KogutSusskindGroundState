import KSVacuum.SixLinks

/-!
# Determinant of the six-link system, including both temporal links
-/

noncomputable section
open MeasureTheory Finset LinearMap
namespace KSVacuum.QuotientVolume.Star

def transformed (r : ℝ) : Six →ₗ[ℝ] Six where
  toFun x :=
    let c := (1-r^2)/2*x 0+(r-r^2)/2*x 2
    ![x 0+(r-r^2)*x 2,r*x 1,r^2*x 2,r*x 3,c+r^2*x 4,c+r^2*x 5]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' k x := by funext i; fin_cases i <;> simp <;> ring

theorem conjugate (r : ℝ) : modes.comp (response r) = (transformed r).comp modes := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i <;> simp [transformed,modes,response,pair,connector] <;> ring

theorem triangular (r : ℝ) :
    Ranked (transformed r) ![1,0,0,0,2,2] ![1,r,r^2,r,r^2,r^2] := by
  intro i x h
  fin_cases i <;> simp [transformed] at h ⊢
  · simp [h 2 (by decide)]
  · simp [h 0 (by decide),h 2 (by decide)]
  · simp [h 0 (by decide),h 2 (by decide)]

theorem determinant (r : ℝ) : (response r).det = r^8 := by
  have h := congrArg (fun A : Six →ₗ[ℝ] Six => A.det) (conjugate r)
  simp only [det_comp,(triangular r).det] at h
  apply mul_left_cancel₀ modes_nonsingular
  rw [h]
  simp [Fin.prod_univ_succ]
  ring

theorem integer (n : ℕ) (hn : 0 < n) (x : Six) :
    let r := (n:ℝ)⁻¹
    connector r x = ((n:ℝ)-1)/(2*n) * (x 0+x 1) + ((n:ℝ)-1)/(2*n^2) * (x 2+x 3) ∧
    (∀ a b : ℝ, pair r a b = ((n:ℝ)+1)/(2*n^2)*a - ((n:ℝ)-1)/(2*n^2)*b) ∧
    r^2 = 1 / (n:ℝ)^2 := by
  have h : (n:ℝ) ≠ 0 := by positivity
  dsimp [connector,pair]
  refine ⟨?_,fun a b => ?_,?_⟩ <;> field_simp
  ring

end KSVacuum.QuotientVolume.Star
