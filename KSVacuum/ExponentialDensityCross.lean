import KSVacuum.ExponentialDensityFrame

/-!
# Transverse rotation and a rank-one correction in the radial direction
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

variable (x y : Color) (i : Fin 3)

def spin (x y : Color) : Color :=
  ![x 1*y 2 - x 2*y 1, x 2*y 0 - x 0*y 2, x 0*y 1 - x 1*y 0]

theorem spin_self : spin x x = 0 := by
  funext i
  fin_cases i <;> simp [spin,mul_comm]

theorem spin_value (a b p q : ℝ) :
    vector ((p • (1 : Q) + (b • embed y + q • embed x)) * star (a • (1 : Q) + b • embed x)) i =
      a*b*y i + b^2/2 * spin x y i + (a*q-b*p)*x i := by
  rw [vector_coord]
  fin_cases i <;>
    simp [spin,tangentCoord,embed_apply,Fin.sum_univ_three,gen,axisQ,Quaternion.inner_def] <;> ring

def radialTerm (x : Color) : Color →L[ℝ] ℝ :=
  c x • fderiv ℝ s x - s x • fderiv ℝ c x

theorem move_spin (h : x ≠ 0) :
    fderiv ℝ (move (rotate x)⁻¹) x y i =
      c x*s x*y i + s x^2/2 * spin x y i + radialTerm x y * x i := by
  rw [move_apply,frame_apply x y h,rotate_explicit,rate,spin_value]
  rfl

theorem radial_term (h : x ≠ 0) :
    c x * s x + radialTerm x x = 1 := by
  obtain ⟨i,hx⟩ : ∃ i, x i ≠ 0 := by
    by_contra! e
    exact h (funext e)
  have w := move_spin x x i h
  rw [radial_eigen,spin_self,Pi.zero_apply,mul_zero,add_zero] at w
  apply mul_right_cancel₀ hx
  rw [add_mul,one_mul,w.symm]

end KSVacuum.Atlas.ExponentialDensity
