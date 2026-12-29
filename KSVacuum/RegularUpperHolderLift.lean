import KSVacuum.RegularUpperHolderWeights
import KSVacuum.RotationFrames

/-!
# Complexifying real diagonal and orthogonal factors
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type} [Fintype I] [DecidableEq I]

open CircleLog (cx cx_star cx_apply)
variable {A B X : Matrix I I ℝ} {t b : ℝ}

theorem cx_diag (v : I → ℝ) :
    cx (diagonal v) = diagonal (fun i => (v i : ℂ)) := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [cx_apply]
  simp [cx_apply,e]

theorem cx_trace (A : Matrix I I ℝ) : (cx A).trace = (A.trace : ℂ) := by
  simp only [Matrix.trace,diag_apply,cx_apply,Complex.ofReal_sum]

theorem cx_contract (h : ‖cx (star A * A)‖ ≤ 1) : ‖cx A‖ ≤ 1 := by
  rw [map_mul,cx_star,star_eq_conjTranspose,l2_opNorm_conjTranspose_mul_self] at h
  nlinarith

theorem cx_orthogonal (h : star A * A = 1) : ‖cx A‖ ≤ 1 := by
  apply cx_contract
  rw [h,map_one]
  exact mat_identity

theorem cx_partial {v : I → ℝ} (e : star A * A = diagonal v)
    (h : ∀ i, |v i| ≤ 1) : ‖cx A‖ ≤ 1 := by
  apply cx_contract
  rw [e,cx_diag]
  exact mat_diag fun i => by simpa only [Complex.norm_real,Real.norm_eq_abs] using h i

theorem Factor.real_around (h : Factor (cx X) t b)
    (p : ‖cx A‖ ≤ 1) (q : ‖cx B‖ ≤ 1) :
    Factor (cx (A * X * B)) t b := by
  rw [map_mul,map_mul]
  exact h.around p q

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
