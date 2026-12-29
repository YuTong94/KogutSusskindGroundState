import KSVacuum.MicroEulerLinear
import KSVacuum.MicroEulerRescale

/-!
# The bounded averaging operator that removes the apparent initial singularity
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

def pathSum : C(I,ℂ) →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ 1).comp (integralL ℂ)

theorem pathSum_eq (p : C(I,ℂ)) : pathSum p = ∫ z in (0:ℝ)..1, extend p z := rfl

theorem pathSum_bound (p : C(I,ℂ)) : ‖pathSum p‖ ≤ ‖p‖ :=
  ((primitive p).norm_coe_le_norm 1).trans (primitive_norm p)

theorem segment_cont (p : C(I,ℂ)) : Continuous (fun a : I => segment a p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact p.continuous.comp (continuous_fst.mul continuous_snd)

def hardy (p : C(I,ℂ)) : C(I,ℂ) :=
  ⟨fun a => pathSum (segment a p),pathSum.continuous.comp (segment_cont p)⟩

def hardyL : C(I,ℂ) →L[ℂ] C(I,ℂ) :=
  LinearMap.mkContinuous
    { toFun := hardy
      map_add' := fun p q => ContinuousMap.ext fun a => _root_.map_add pathSum
        (segment a p) (segment a q)
      map_smul' := fun c p => ContinuousMap.ext fun a => map_smul pathSum c (segment a p) }
    1 (by
      intro p
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg p)).mpr fun a =>
        (pathSum_bound (segment a p)).trans (segment_norm a p))

theorem hardyL_apply (p : C(I,ℂ)) (a : I) : hardyL p a = pathSum (segment a p) := rfl

theorem hardyL_identity (p : C(I,ℂ)) (a : I) : (a:ℝ) • hardyL p a = primitive p a := by
  have c : (∫ z in (0:ℝ)..1, extend (segment a p) z) =
      ∫ z in (0:ℝ)..1, extend p ((a:ℝ)*z) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro z hz
    change extend (segment a p) z = extend p ((a:ℝ)*z)
    simp only [extend,Set.projIcc_of_mem zero_le_one hz,segment_apply,
      Set.projIcc_of_mem zero_le_one (unitInterval.mul_mem a.2 hz)]
    rfl
  rw [hardyL_apply,pathSum_eq,c,intervalIntegral.smul_integral_comp_mul_left,mul_zero,mul_one]
  rfl

theorem hardyL_start (p : C(I,ℂ)) : hardyL p 0 = p 0 := by
  have e : segment 0 p = constantL ℂ (p 0) := ContinuousMap.ext fun t => by
    rw [segment_apply,zero_mul,constantL_apply]
  rw [hardyL_apply,e,pathSum_eq]
  change (∫ _ in (0:ℝ)..1, p 0) = p 0
  simp

end KSVacuum.Physical.MicroEuler
