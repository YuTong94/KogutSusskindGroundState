import KSVacuum.CoverKernelSemigroupDiagonal
import KSVacuum.MicroHeatReindex
import KSVacuum.ScalarAction
import KSVacuum.PWHeatLimit

/-!
# Exact normalization of the magnetic generator on a square lattice
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

variable {N : ℕ} [NeZero N]

theorem squareContinuous : Continuous (@squareSpatial N _) :=
  continuous_pi fun _ => continuous_apply _

def squareField (N : ℕ) [NeZero N] : Scalar N :=
  ⟨spatialPotential ∘ squareSpatial,spatialPotential_continuous.comp squareContinuous⟩

theorem squareField_nonneg (U : Config N) : 0 ≤ squareField N U :=
  (spatialPotential_range (squareSpatial U)).1

theorem squareField_action (hn : 0 < N) (v : Hilbert N) :
    magneticOp hn v = (N:ℝ)^2 • Scalar.action (squareField N) v := by
  have h : ∀ᵐ U ∂law N, magneticOp hn v U = (mag hn U : ℂ) * v U :=
    Multiplier.value (⟨mag hn,mag_measurable hn,fun z =>
      (abs_of_nonneg (mag_bounds hn z).1).le.trans
        (mag_bounds hn z).2⟩ : Multiplier (Config N) (8*(N:ℝ)^4)) v
  rw [← Scalar.action_scale]
  apply Lp.ext
  filter_upwards [h,Scalar.value ((N:ℝ)^2 • squareField N) v] with U e b
  rw [b,e,square_mag hn]
  rfl

omit [NeZero N] in
theorem scale_equation {L x r e : ℝ} {z w : ℂ} (hL : 0 < L) (hx : 0 < x)
    (h : ((r/x-e:ℝ):ℂ) * z = (((x^2)⁻¹:ℝ):ℂ) * (((L^2:ℝ):ℂ) * w)) :
    ((r/L:ℝ):ℂ) * z - (((x/L)⁻¹:ℝ):ℂ) * w = ((x/L*e:ℝ):ℂ) * z := by
  have b := congrArg (fun t : ℂ => ((x/L:ℝ):ℂ) * t) h
  rw [← mul_assoc,← mul_assoc _ _ (_ * w),← mul_assoc _ _ w,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,
    show x/L * (r/x-e) = r/L - x/L*e from by field_simp,
    show x/L * (x^2)⁻¹ * L^2 = (x/L)⁻¹ from by field_simp,
    Complex.ofReal_sub,sub_mul] at b
  linear_combination b

end KSVacuum.Physical.PW.Micro.Evolution
