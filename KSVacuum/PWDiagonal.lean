import KSVacuum.PWUnitary

/-!
# Reduction of any unit quaternion to a diagonal one by conjugation
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Quadrature.Hopf

theorem diag_param (p : GroupQ) :
    ∃ z : GroupQ, B z = 0 ∧ a z = a p := by
  let x := Real.sqrt (b p ^ 2 + c p ^ 2 + d p ^ 2)
  have h : ‖(⟨a p,x,0,0⟩ : ℍ)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_components,one_pow]
    simp only [x,zero_pow (by decide : 2 ≠ 0),add_zero]
    rw [Real.sq_sqrt (by positivity)]
    linarith only [sum_sq p]
  exact ⟨Haar.unit _ h,rfl,rfl⟩

theorem conjugator (p z : GroupQ) (ha : a z = a p) :
    reprQ p * (reprQ p - reprQ z⁻¹) = (reprQ p - reprQ z⁻¹) * reprQ z := by
  have e : reprQ p + reprQ p⁻¹ = reprQ z + reprQ z⁻¹ := by
    change reprQ p + star (reprQ p) = reprQ z + star (reprQ z)
    unfold a at ha
    ext <;> simp [ha]
  have l : reprQ p * reprQ p⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have r : reprQ z⁻¹ * reprQ z = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  have t := congrArg (reprQ p * ·) e
  rw [mul_add,mul_add,l] at t
  rw [mul_sub,sub_mul,r]
  linear_combination (norm := abel) t

theorem diagonalize (p : GroupQ) :
    ∃ u z : GroupQ, B z = 0 ∧ p = u*z*u⁻¹ := by
  obtain ⟨z,hz,ha⟩ := diag_param p
  by_cases h : reprQ p = reprQ z⁻¹
  · have e : p = z⁻¹ := Subtype.ext h
    exact ⟨1,p,by rw [e,B_inv,hz,neg_zero],by group⟩
  let v := reprQ p - reprQ z⁻¹
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let u := Haar.unit (‖v‖⁻¹ • v) (by rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hv.ne'])
  have e : p*u = u*z := by
    apply Subtype.ext
    change reprQ (p*u) = reprQ (u*z)
    rw [map_mul,map_mul]
    change reprQ p * (‖v‖⁻¹ • v) = (‖v‖⁻¹ • v)*reprQ z
    rw [mul_smul_comm,smul_mul_assoc]
    exact congrArg (‖v‖⁻¹ • ·) (conjugator p z ha)
  exact ⟨u,z,hz,by rw [← e,mul_inv_cancel_right]⟩

theorem diag_distance (z : GroupQ) (h : B z = 0) : ‖A z - 1‖ = ‖reprQ z - 1‖ := by
  have hc : c z = 0 := congrArg Complex.re h
  have hd : d z = 0 := congrArg Complex.im h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_components,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  unfold c at hc
  unfold d at hd
  simp [A,a,b,hc,hd,sq]

end KSVacuum.Physical.PW
