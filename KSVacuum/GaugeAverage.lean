import KSVacuum.TemporalGauge

/-!
# The real gauge average is the self-adjoint physical projection
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar
set_option maxHeartbeats 180000

variable {N m : ℕ} (p : Problem N m) {x u r t : ℝ}

variable (hn : 0 < N)

theorem continuous_realPull (v : RealSpace N) : Continuous (fun g => realPull hn g v) := by
  rw [Metric.continuous_iff]
  intro g ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp (continuous_pull hn (includeReal N v)) g ε hε
  refine ⟨δ,hδ,?_⟩
  intro y hy
  have t := h y hy
  rw [dist_eq_norm,← real_norm,map_sub,realPull_eq,realPull_eq]
  rwa [dist_eq_norm] at t

def avgReal (v : RealSpace N) : RealSpace N := ∫ g, realPull hn g v ∂temporal N

theorem realPull_int (v : RealSpace N) : Integrable (fun g => realPull hn g v) (temporal N) :=
  (continuous_realPull hn v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem avgReal_eq (v : RealSpace N) :
    includeReal N (avgReal hn v) = meanGauge hn (includeReal N v) := by
  rw [avgReal,← (includeReal N).integral_comp_comm (realPull_int hn v),meanGauge]
  exact integral_congr_ae (Eventually.of_forall fun g => realPull_eq hn g v)

theorem avgReal_fixed (v : RealSpace N) : includeReal N (avgReal hn v) ∈ invariant hn := by
  rw [avgReal_eq]
  exact meanGauge_fixed _ _

theorem avgReal_pair {w : RealSpace N} (hw : includeReal N w ∈ invariant hn) (v : RealSpace N) :
    ⟪w,avgReal hn v⟫_ℝ = ⟪w,v⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [← real_pair,← real_pair,avgReal_eq,meanGauge_pair _ hw]

theorem avgReal_symm (v w : RealSpace N) :
    ⟪avgReal hn v,w⟫_ℝ = ⟪v,avgReal hn w⟫_ℝ := by
  rw [← avgReal_pair hn (avgReal_fixed hn v) w, real_inner_comm,
    avgReal_pair hn (avgReal_fixed hn w) v,real_inner_comm]

theorem avgReal_pair_integral (v w : RealSpace N) :
    ⟪w,avgReal hn v⟫_ℝ = ∫ g, ⟪w,realPull hn g v⟫_ℝ ∂temporal N := by
  rw [integral_inner (realPull_int hn v),avgReal]

end KSVacuum.Physical
