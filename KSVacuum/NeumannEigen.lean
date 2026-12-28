import KSVacuum.NeumannCosine

/-!
# The range of the Neumann Laplacian contains the nonconstant product cosines
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

namespace Box
variable {B : Box I} {w : I → ℝ}

/-- A product of cosine modes is an exact Neumann test. -/
def trial (h : B.Admissible w) : Test B where
  g i := B.mode w (step i)
  h i j := B.mode w (step j + step i)
  k i j := B.mode w (step j + step j + step i)
  dg i j := B.dmode w _ _
  symm i j := by rw [add_comm]
  dh i j := B.dmode w _ _
  mixed i j := by rw [add_right_comm (step j) (step j)]; exact B.dmode w _ _
  normal i := B.mode_face w h i _ (step_self i)
  cross i j ne := B.mode_face w h j _ (by rw [Pi.add_apply, step_ne ne.symm, add_zero, step_self])

theorem eigen (P : Potential I) (h : B.Admissible w) :
    (trial h).D (P.scaled 0) = (∑ i, w i ^ 2) • B.mode w 0 := by
  simp [Test.D, Test.R, Potential.scaled, trial, mode_double, sum_smul]

theorem represent (P : Potential I) (h : B.Admissible w) :
    ∃ (v : Test B) (a : ℝ), v.D (P.scaled 0) + a • (1 : Fn I) = B.mode w 0 := by
  by_cases e : ∀ i, w i = 0
  · refine ⟨Test.zero B, 1, ?_⟩
    ext x
    simp [Test.D_zero, mode_zero, e]
  push Not at e
  obtain ⟨i, hi⟩ := e
  have q : 0 < ∑ j, w j^2 :=
    (sq_pos_of_ne_zero hi).trans_le (single_le_sum (f := fun j => w j^2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  refine ⟨(trial h).scale (∑ j, w j^2)⁻¹, 0, ?_⟩
  rw [Test.D_scale, eigen, inv_smul_smul₀ q.ne', zero_smul, add_zero]

end Box

end KSVacuum.Neumann
