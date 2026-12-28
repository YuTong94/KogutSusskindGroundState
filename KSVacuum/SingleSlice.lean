import KSVacuum.ClosedTrace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The unweighted one-slice law depends only on the total time
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

open TimeRing
variable {α : ℝ} {l : ℕ}

open scoped ENNReal

def sliceLaw (ht : 0 < t) := (law N).withDensity fun U => ENNReal.ofReal (p.density ht U U)

instance slice_finite : IsFiniteMeasure (p.sliceLaw ht) := by
  unfold sliceLaw
  simp_rw [p.density_diag]
  exact isFiniteMeasure_withDensity_ofReal (p.density_integrable ht).hasFiniteIntegral

theorem slice_integral (f : Scalar N) :
    ∫ U, f U ∂p.sliceLaw ht = (p.heatExpansion ht 0).test (onReal f) := by
  have a : Measurable (fun U => p.density ht U U) :=
    by
      have b := (p.density_measurable ht).comp
        (show Measurable (fun U : Config N => (U,U)) from measurable_id'.prodMk measurable_id')
      exact b
  rw [sliceLaw,integral_withDensity_eq_integral_toReal_smul a.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),p.test_multiplier]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [ENNReal.toReal_ofReal (p.density_range ht U U).1,smul_eq_mul,mul_comm]

theorem heat_iterate_coeff (l i : ℕ) (v : RealSpace N) :
    ⟪p.basisReal i,((p.heatOp hd)^l) v⟫_ℝ =
      decay p.level (l*δ) i * ⟪p.basisReal i,v⟫_ℝ := by
  induction l with
  | zero => simp [decay]
  | succ l ih =>
    rw [pow_succ']
    change ⟪_,p.heatOp hd (((p.heatOp hd)^l) v)⟫_ℝ = _
    rw [p.heat_coeff,ih,← mul_assoc,decay,decay,decay,← exp_add,Nat.cast_succ]
    congr 2
    ring

include hd in
theorem unweighted_mark (e : t = l*δ) (hl : 0 < l) (f : Scalar N) :
    p.markedAt δ 0 l f = (p.heatExpansion ht 0).test (onReal f) := by
  have a := p.marked_series hd 0 l f
  rw [p.zero_step,p.weight_zero,one_mul] at a
  apply a.unique
  apply ((p.heatExpansion ht 0).test_sum _).congr_fun
  intro i
  rw [p.heat_decay,p.heat_iterate_coeff hd,← mul_assoc,decay,decay,decay,← exp_add]
  have k : (l.pred:ℝ) + 1 = l := by exact_mod_cast (Nat.succ_pred_eq_of_pos hl)
  rw [show -δ*p.level i + -(↑l.pred*δ)*p.level i = -t*p.level i by rw [e,← k]; ring]
  rfl

theorem single_slice (e : t = l*δ) (i : Fin l) :
    (p.pathLaw hd l).map (fun z => z i) = p.sliceLaw ht := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (measurable_pi_apply i).aemeasurable f.continuous.aestronglyMeasurable]
  have a := p.marked_formula hd (le_refl (0:ℝ)) f.toContinuousMap i
  have b (z : Paths (Config N) l) : p.weightsAt δ 0 z = 1 := by
    simp [weightsAt,times,p.weight_zero]
  simp only [b,one_mul] at a
  exact a.trans ((p.unweighted_mark ht hd e (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) _).trans (p.slice_integral ht _).symm)

end Problem
end KSVacuum.Physical
