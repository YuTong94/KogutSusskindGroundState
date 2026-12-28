import KSVacuum.ResidualVolume

/-!
# Haar change of variables on all residual links
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas
open Initialization Initialization.Cells Haar
set_option maxRecDepth 6000

variable {S N : ℕ} (hn : 0 < N) (hS : 2 ≤ S) (hN : N ≤ S)

open Physical.Tensor
variable {d : ℝ}

variable {f g : Residual N → ℂ}

def expArray (x : Residual N) (i : Free N) := rotate (group x i)
def logArray (U : Free N → SU2) : Residual N := WithLp.toLp 2 fun i => angle (U i.1) i.2
def chart (d : ℝ) (N : ℕ) := (univ : Set (Free N)).pi (fun _ => patch d)

theorem chart_meas : MeasurableSet (chart d N) :=
  MeasurableSet.univ_pi fun _ => (open_patch d).measurableSet

theorem logArray_meas : Measurable (logArray (N := N)) := by
  unfold logArray
  apply (PiLp.volume_preserving_toLp _).measurable.comp
  exact measurable_pi_iff.mpr fun i => (measurable_pi_apply i.2).comp
    (continuous_angle.measurable.comp (measurable_pi_apply i.1))

def normalizeAt (d : ℝ) (U : Free N → SU2) :=
  ∏ i, (Real.sqrt (haarJac d (angle (U i))))⁻¹

def localWave (d : ℝ) (f : Residual N → ℂ) (U : Free N → SU2) :=
  normalizeAt d U • f (logArray U)

def wrapAll (d : ℝ) (f : Residual N → ℂ) :=
  (chart d N).indicator (localWave d f)

theorem localWave_meas (d : ℝ) (hf : Measurable f) : Measurable (localWave d f) :=
  (Finset.measurable_prod _ fun i _ => (((haarJac_smooth d 0).continuous.measurable.comp
    continuous_angle.measurable).comp (measurable_pi_apply i)).sqrt.inv).smul
    (hf.comp logArray_meas)

namespace LinkBox
variable (h : LinkBox d)
include h

theorem array_law (N : ℕ) : MeasurePreserving expArray
    ((volume.restrict (domain d N)).withDensity (residualJac d))
    ((Haar.product probability (Free N)).restrict (chart d N)) := by
  rw [Haar.product,chart,Measure.restrict_pi_pi]
  exact (measurePreserving_pi _ _ (f := fun _ => rotate) (fun _ => h.haar)).comp
    (h.group_law N)

theorem log_exp {x : Residual N} (hx : x ∈ domain d N) :
    logArray (expArray x) = x := by
  ext i
  exact congrFun (h.inverse _ (domain_iff.mp hx i.1)) i.2

theorem cancel {x : Residual N} (hx : x ∈ domain d N) :
    (residualJac d x).toReal * (normalizeAt d (expArray x))^2 = 1 := by
  rw [residualJac,densityArray,normalizeAt,ENNReal.toReal_prod,← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  have k := domain_iff.mp hx i
  have p := h.jac_pos k
  rw [expArray,h.inverse _ k,ENNReal.toReal_ofReal p.le,inv_pow,Real.sq_sqrt p.le,
    mul_inv_cancel₀ p.ne']

theorem local_pair {x : Residual N} (hx : x ∈ domain d N) :
    (residualJac d x).toReal • ⟪localWave d f (expArray x),localWave d g (expArray x)⟫_ℂ =
      ⟪f x,g x⟫_ℂ := by
  rw [localWave,localWave,h.log_exp hx,
    ← algebraMap_smul ℂ (normalizeAt d (expArray x)) (f x),
    ← algebraMap_smul ℂ (normalizeAt d (expArray x)) (g x),
    RCLike.algebraMap_eq_ofReal,inner_smul_real_left,inner_smul_real_right,
    smul_smul,smul_smul,mul_assoc,← sq,h.cancel hx,one_smul]

end LinkBox
end KSVacuum.Atlas
