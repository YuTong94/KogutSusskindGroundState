import KSVacuum.HopfEvaluation
import KSVacuum.AngularLog

/-!
# Unit circles through any two group elements preserve chord distances
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open scoped InnerProductSpace

structure Direction where
  u : ℍ
  imag : u.re = 0
  norm : ‖u‖ = 1

namespace Direction
variable (a : Direction) (p : GroupQ)

def line (z : ℂ) := z.re • (1:ℍ) + z.im • a.u

theorem line_norm (z : ℂ) : ‖a.line z‖ = ‖z‖ := by
  have e : ⟪(1:ℍ),a.u⟫_ℝ = 0 := by
    rw [real_inner_comm,Quaternion.inner_def,star_one,mul_one,a.imag]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [line,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,e,norm_smul,norm_smul,
    norm_one,a.norm,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs,
    Complex.sq_norm,Complex.normSq_apply]
  ring

theorem line_sub (z w : ℂ) : a.line z - a.line w = a.line (z-w) := by
  simp only [line,Complex.sub_re,Complex.sub_im,sub_smul]
  abel

def circle (z : ℂ) (hz : ‖z‖ = 1) := Haar.unit (a.line z) ((a.line_norm _).trans hz) * p

theorem circle_val (z : ℂ) (hz : ‖z‖ = 1) :
    reprQ (a.circle p z hz) = a.line z * reprQ p := map_mul reprQ _ _

theorem circle_one : a.circle p 1 norm_one = p := by
  apply Subtype.ext
  change reprQ (a.circle p 1 norm_one) = reprQ p
  rw [circle_val]
  simp [line]

theorem circle_chord (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖reprQ (a.circle p z hz) - reprQ (a.circle p w hw)‖ = ‖z-w‖ := by
  rw [circle_val,circle_val,← sub_mul,line_sub,norm_mul,line_norm,repr_unit,mul_one]

end Direction

theorem through (p q : GroupQ) :
    ∃ (a : Direction) (z : ℂ) (hz : ‖z‖ = 1), a.circle p z hz = q := by
  let x := reprQ (q*p⁻¹)
  obtain ⟨u,i,h,k⟩ := im_direction x
  let a : Direction := ⟨u,i,h⟩
  let z : ℂ := ⟨x.re,‖x.im‖⟩
  have e : a.line z = x := by
    change x.re • (1:ℍ) + ‖x.im‖ • u = x
    rw [k,show x.re • (1:ℍ) = (x.re:ℍ) by ext <;> simp,Quaternion.re_add_im]
  have hz : ‖z‖ = 1 := by rw [← a.line_norm,e]; exact repr_unit _
  refine ⟨a,z,hz,?_⟩
  have l : Haar.unit (a.line z) ((a.line_norm z).trans hz) = q*p⁻¹ := Subtype.ext e
  rw [Direction.circle,l,inv_mul_cancel_right]

end KSVacuum.Quadrature.Hopf
