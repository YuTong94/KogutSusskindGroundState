import KSVacuum.PWCasimir
import KSVacuum.SimulationCeiling
import KSVacuum.SelectionPowers
import KSVacuum.CodeReflection

/-!
# Factorization of the actual kinetic pulse into one-link diagonal phases
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor Test Quadrature Poly
variable {N n : ℕ} {hn : 0 < N}
open Simulation
attribute [local instance] Physical.complete

def linkPhase (x h : ℝ) (i : Idx n) :=
  Complex.exp (-Adiabatic.phase h * ((x:ℂ)/2) * (Test.weight i.1.val:ℂ))

theorem phase_unit (x h : ℝ) (i : Idx n) : ‖linkPhase x h i‖ = 1 := by
  rw [linkPhase,Complex.norm_exp]
  simp [Adiabatic.phase]

theorem phase_prod (x h : ℝ) (i : Multi N n) :
    ∏ e, linkPhase x h (i e) =
    Complex.exp (-Adiabatic.phase h * ((x:ℂ)/2) * (energy i:ℂ)) := by
  simp only [energy,Complex.ofReal_sum,mul_sum,Complex.exp_sum,profile,linkPhase]

theorem generator (hn : 0 < N) (x : ℝ) (i : Multi N n) :
    Ramp.K hn .full n x (state hn i) =
      ((x:ℂ)/2 * (energy i:ℂ)) • (state hn i) := by
  change (x/2) • kinetic (embed hn .full n) (state hn i) = _
  erw [RCLike.real_smul_eq_coe_smul (K := ℂ) (x/2) (kinetic (embed hn .full n) (state hn i))]
  rw [kinetic_state,smul_smul]
  change ((↑(x/2):ℂ) * (energy i:ℂ)) • state hn i = _
  rw [Complex.ofReal_div,Complex.ofReal_ofNat]

theorem phase_basis (hn : 0 < N) (x h : ℝ) (i : Multi N n) :
    pulse h (Ramp.K hn .full n x) (fullBasis hn n i) =
      (∏ e, linkPhase x h (i e)) • fullBasis hn n i := by
  rw [fullBasis_apply,phase_prod,pulse]
  apply Measurement.Selection.evolve
  change (-Adiabatic.phase h) • Ramp.K hn .full n x (state hn i) = _
  rw [generator,smul_smul,mul_assoc]

theorem phase_code {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : band hn .full n →ₗᵢ[ℂ] F) (x h : ℝ) (i : Multi N n) :
    extendGate J (pulse h (Ramp.K hn .full n x)) (J (fullBasis hn n i)) =
      (∏ e, linkPhase x h (i e)) • J (fullBasis hn n i) := by
  rw [extend_code,phase_basis,map_smul]

end KSVacuum.Physical.PW
