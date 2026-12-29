import KSVacuum.MicroEulerAmbient

/-!
# Dimension-free quadratic remainder for a unit quaternion plaquette
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace

variable {a b c d A B C D : ℍ}

theorem adj_right (x y z : ℍ) : ⟪x*y,z⟫ = ⟪z*star y,x⟫ := by
  rw [real_inner_comm x (z*star y),Quaternion.inner_def,Quaternion.inner_def,
    star_mul,star_star,mul_assoc]

theorem adj_left (x y z : ℍ) : ⟪x*y,z⟫ = ⟪star x*z,y⟫ := by
  simp [Quaternion.inner_def]
  ring

def linearFace (a b c d A B C D : ℍ) : ℝ :=
  ⟪c*d*star b,A-a⟫ + ⟪star a*(c*d),B-b⟫ +
  ⟪a*b*star d,C-c⟫ + ⟪star c*(a*b),D-d⟫

theorem face_expansion (a b c d A B C D : ℍ) :
    ⟪A*B,C*D⟫ - ⟪a*b,c*d⟫ - linearFace a b c d A B C D =
      ⟪(A-a)*(B-b),c*d⟫ + ⟪A*B-a*b,C*D-c*d⟫ + ⟪a*b,(C-c)*(D-d)⟫ := by
  rw [linearFace,← adj_right,← adj_left,← adj_right,← adj_left,
    real_inner_comm (a*b) ((C-c)*d),real_inner_comm (a*b) (c*(D-d))]
  simp only [sub_mul,mul_sub,inner_sub_left,inner_sub_right]
  ring

theorem unit_mul_change (b₀ : ‖b‖ = 1) (a₁ : ‖A‖ = 1) :
    ‖A*B-a*b‖ ≤ ‖A-a‖ + ‖B-b‖ := by
  rw [show A*B-a*b = (A-a)*b + A*(B-b) by rw [sub_mul,mul_sub]; abel]
  exact (norm_add_le ..).trans_eq (by rw [norm_mul,norm_mul,b₀,a₁,mul_one,one_mul])

theorem face_remainder (xa : ‖a‖ = 1) (xb : ‖b‖ = 1) (xc : ‖c‖ = 1) (xd : ‖d‖ = 1)
    (yA : ‖A‖ = 1) (yC : ‖C‖ = 1) (B D : ℍ) :
    ⟪A*B,C*D⟫ - ⟪a*b,c*d⟫ - linearFace a b c d A B C D ≤
      3/2 * (‖A-a‖^2 + ‖B-b‖^2 + ‖C-c‖^2 + ‖D-d‖^2) := by
  rw [face_expansion]
  have e := real_inner_le_norm ((A-a)*(B-b)) (c*d)
  have g := real_inner_le_norm (a*b) ((C-c)*(D-d))
  rw [norm_mul,norm_mul,xc,xd,one_mul,mul_one] at e
  rw [norm_mul,norm_mul,xa,xb,one_mul,one_mul] at g
  have f := (real_inner_le_norm (A*B-a*b) (C*D-c*d)).trans
    (mul_le_mul (unit_mul_change xb yA) (unit_mul_change xd yC)
      (norm_nonneg _) (by positivity))
  refine (add_le_add (add_le_add e f) g).trans ?_
  linarith only [sq_nonneg (‖A-a‖-‖B-b‖),sq_nonneg (‖A-a‖-‖C-c‖),
    sq_nonneg (‖A-a‖-‖D-d‖),sq_nonneg (‖B-b‖-‖C-c‖),sq_nonneg (‖B-b‖-‖D-d‖),
    sq_nonneg (‖C-c‖-‖D-d‖)]

end KSVacuum.Physical.MicroEuler
