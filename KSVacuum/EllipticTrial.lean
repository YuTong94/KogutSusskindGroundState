import KSVacuum.EllipticTestWork

/-!
# Finite-action absolutely continuous paths between prescribed spatial traces
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {Z : Finset (Site N)}
open Filter
variable {F D' : ℝ → Fields N}

def actionPower (c : ℝ) (x y z : Nodes N) :=
  c⁻¹ * (‖x‖^2 + ‖y‖^2) + c * ‖z‖^2

def trialPower (k : ℕ) (c : ℝ) (Q : Slice N) (X V : ℝ → Fields N) (t : ℝ) :=
  actionPower c
    (component 0 N (V t) - difference k 0 N (component 2 N Q.field))
    (component 1 N (V t) - difference k 1 N (component 2 N Q.field))
    (magneticCurl k N (X t))

def freePower (k : ℕ) (c : ℝ) (X V : ℝ → Fields N) (t : ℝ) :=
  actionPower c (component 0 N (V t)) (component 1 N (V t)) (magneticCurl k N (X t))

structure Trial (k : ℕ) (c : ℝ) (Q U : Slice N) where
  X : ℝ → Fields N
  V : ℝ → Fields N
  ac : AbsolutelyContinuousOnInterval X 0 1
  deriv : AlmostDeriv X V
  left : Vanishes (X 0 - Q.field)
  right : Vanishes (X 1 - U.field)
  finite : IntervalIntegrable (trialPower k c Q X V) MeasureTheory.volume 0 1

omit [NeZero N] in
theorem vanishes_zero : Vanishes (0 : Fields N) := ⟨map_zero _,map_zero _⟩

theorem full_power (k : ℕ) (c t : ℝ) (Q U : Slice N) :
    trialPower k c Q (fun s => path k c s Q U) (fun s => drift k c s Q U) t =
    cellPower k c t univ Q U := by
  simp only [trialPower,actionPower,cellPower,cut_univ,path_velocity,path_curl]

def interpolant (k : ℕ) (c : ℝ) (Q U : Slice N) : Trial k c Q U where
  X t := path k c t Q U
  V t := drift k c t Q U
  ac := absolute_path ..
  deriv := Eventually.of_forall fun _ _ => path_deriv ..
  left := by rw [path_zero,sub_self]; exact vanishes_zero
  right := by rw [path_one,sub_self]; exact vanishes_zero
  finite := by
    rw [funext (fun t => full_power k c t Q U)]
    exact (cellPower_continuous ..).intervalIntegrable _ _

namespace Trial
variable (A : Trial k c Q U)

def value := (1/2:ℝ) * ∫ t in (0:ℝ)..1, trialPower k c Q A.X A.V t
def remainder (t : ℝ) := A.X t - path k c t Q U
def errorSpeed (t : ℝ) := A.V t - drift k c t Q U

theorem interp_value (k : ℕ) (c : ℝ) (Q U : Slice N) :
    (interpolant k c Q U).value = cellEnergy k c univ Q U := by
  simp only [value,interpolant,full_power,cellEnergy]

theorem ac_remainder : AbsolutelyContinuousOnInterval A.remainder 0 1 :=
  A.ac.sub (absolute_path ..)

theorem error_deriv : AlmostDeriv A.remainder A.errorSpeed := by
  filter_upwards [A.deriv] with t h b
  exact (h b).fun_sub (path_deriv ..)

theorem zero_left : Vanishes (A.remainder 0) := by
  rw [remainder,path_zero]
  exact A.left

theorem zero_right : Vanishes (A.remainder 1) := by
  rw [remainder,path_one]
  exact A.right

end Trial

end KSVacuum.Uneven.Slab.Elliptic
