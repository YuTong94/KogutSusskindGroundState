import KSVacuum.NeumannOperator

/-!
# Mixed Bochner identity, with the boundary terms checked on each face
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

variable {B : Box I} (P : Potential I) (v : Test B)

theorem weighted_flux {i : I} {f g : Fn I} (d : Slope i f g) (z : B.Vanish i f) :
    B.W P.U g = B.W P.U (P.A i * f) := by
  have e := B.flux i ((P.dU i).weight.mul d)
    (by intro x hx; simp [z x hx])
  rw [← sub_eq_zero, ← map_sub, Box.W_apply]
  convert e using 2
  ring

namespace Test

theorem parts (i : I) {f df : Fn I} (d : Slope i f df) :
    B.W P.U (v.R P i * f) = B.W P.U (v.g i * df) := by
  have e := weighted_flux (B := B) P ((v.dg i i).mul d)
    (by intro x hx; simp [v.normal i x hx])
  rw [← sub_eq_zero, ← map_sub]
  rw [← sub_eq_zero, ← map_sub] at e
  convert congrArg Neg.neg e using 1
  · rw [← map_neg]
    congr 1
    unfold R
    ring
  · rw [neg_zero]

theorem mean_R (i : I) : B.W P.U (v.R P i) = 0 := by
  simpa using v.parts P i (Slope.one i)

theorem mixed_parts (i j : I) :
    B.W P.U (v.g i * (P.A j * v.h i j - v.k i j)) = B.W P.U (v.h i j ^ 2) := by
  have dg : Slope j (v.g i) (v.h i j) := by rw [v.symm]; exact v.dg j i
  have e := weighted_flux (B := B) P (dg.mul (v.mixed i j)) (by
    intro x hx
    by_cases h : i = j
    · subst j; simp [v.normal i x hx]
    · simp [v.cross i j h x hx])
  rw [← sub_eq_zero, ← map_sub]
  rw [← sub_eq_zero, ← map_sub] at e
  convert congrArg Neg.neg e using 1
  · rw [← map_neg]
    congr 1
    ring
  · rw [neg_zero]

/-- No Hessian symmetry is required here. -/
theorem bochner (i j : I) :
    B.W P.U (v.R P i * v.R P j) =
      B.W P.U (v.h i j ^ 2) + B.W P.U (v.g i * (P.H i j * v.g j)) := by
  have e := v.parts P i (((P.dA i j).mul (v.dg i j)).sub (v.dh i j))
  rw [show v.R P j = P.A j * v.g j - v.h j j from rfl, e, ← v.mixed_parts P i j, ← map_add]
  congr 1
  ring

theorem mean_D : B.W P.U (v.D P) = 0 := by simp [D, map_sum, mean_R]

theorem mean_DW (w : I → ℝ) : B.W P.U (v.DW P w) = 0 := by
  simp [DW, map_sum, mean_R]

theorem parts_D (f : Fn I) (df : I → Fn I) (d : ∀ i, Slope i f (df i)) :
    B.W P.U (v.D P * f) = ∑ i, B.W P.U (v.g i * df i) := by
  rw [D, sum_mul, map_sum]
  exact sum_congr rfl fun i _ => v.parts P i (d i)

theorem parts_DW (w : I → ℝ) (f : Fn I) (df : I → Fn I) (d : ∀ i, Slope i f (df i)) :
    B.W P.U (v.DW P w * f) = ∑ i, w i^2 * B.W P.U (v.g i * df i) := by
  simp only [DW, sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  exact sum_congr rfl fun i _ => congrArg _ (v.parts P i (d i))

end Test

end KSVacuum.Neumann
