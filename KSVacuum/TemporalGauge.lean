import KSVacuum.ModeFiniteness

/-!
# A time link at every vertex as an independent Haar gauge
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar
set_option maxHeartbeats 180000

variable {N m : ℕ} (p : Problem N m) {x u r t : ℝ}


abbrev temporal (N : ℕ) := product probability (Sites N)

variable (hn : 0 < N)

theorem temporal_right (g : Gauge N) :
    MeasurePreserving (fun u => u*g) (temporal N) (temporal N) :=
  measurePreserving_pi (fun _ => probability) (fun _ => probability)
    (fun i => measurePreserving_mul_right probability (g i))

def meanGauge (v : Hilbert N) : Hilbert N := ∫ g, pull hn g v ∂temporal N

theorem pull_int (v : Hilbert N) : Integrable (fun g => pull hn g v) (temporal N) :=
  (continuous_pull hn v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem meanGauge_fixed (v : Hilbert N) : meanGauge hn v ∈ invariant hn := by
  intro u
  have t := temporal_right u
  have k := integral_map (μ := temporal N) t.measurable.aemeasurable
    (f := fun g => pull hn g v) (continuous_pull hn v).aestronglyMeasurable
  rw [t.map_eq] at k
  unfold meanGauge
  refine Eq.trans ((pull hn u).toContinuousLinearMap.integral_comp_comm (pull_int hn v)).symm ?_
  refine Eq.trans ?_ k.symm
  exact integral_congr_ae (Eventually.of_forall fun g => (pull_mul hn g u v).symm)

theorem meanGauge_pair {w : Hilbert N} (hw : w ∈ invariant hn) (v : Hilbert N) :
    ⟪w,meanGauge hn v⟫_ℂ = ⟪w,v⟫_ℂ := by
  have e (g : Gauge N) : ⟪w,pull hn g v⟫_ℂ = ⟪w,v⟫_ℂ := by
    have h := (pull hn g).inner_map_map w v
    rw [show pull hn g w = w from hw g] at h
    exact h
  unfold meanGauge
  rw [← integral_inner (pull_int hn v)]
  simp only [e,integral_const,probReal_univ,one_smul]

theorem meanGauge_mem (v : Hilbert N) (E : Submodule ℂ (Hilbert N)) [FiniteDimensional ℂ E]
    (h : ∀ g, pull hn g v ∈ E) : meanGauge hn v ∈ E := by
  apply E.starProjection_eq_self_iff.mp
  rw [meanGauge,← E.starProjection.integral_comp_comm (pull_int hn v)]
  exact integral_congr_ae (Eventually.of_forall fun g => E.starProjection_eq_self_iff.mpr (h g))

def realPull (g : Gauge N) : RealSpace N →ₗᵢ[ℝ] RealSpace N :=
  Lp.compMeasurePreservingₗᵢ ℝ (transform hn g) (transform_preserves hn g)

theorem realPull_value (g : Gauge N) (v : RealSpace N) :
    ⇑(realPull hn g v) =ᵐ[law N] v ∘ transform hn g :=
  Lp.coeFn_compMeasurePreserving _ (transform_preserves hn g)

theorem realPull_eq (g : Gauge N) (v : RealSpace N) :
    includeReal N (realPull hn g v) = pull hn g (includeReal N v) := by
  apply Lp.ext
  filter_upwards [realPull_value hn g v,real_value (realPull hn g v),pull_ae hn g (includeReal N v),
    (transform_preserves hn g).quasiMeasurePreserving.ae_eq_comp (real_value v)] with U e b k h
  rw [b,k,h,e]
  rfl

end KSVacuum.Physical
