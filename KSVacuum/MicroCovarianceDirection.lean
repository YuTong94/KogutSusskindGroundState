import KSVacuum.MicroCovariancePath
import KSVacuum.MicroCovarianceContraction
import KSVacuum.MicroTransportRotation

/-!
# Differential of a frame-transformed angular variation in complex transport coordinates
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace FrameShift

variable (R : FrameShift N M)
variable {r s : ℝ} {X Y : State N M}

omit [NeZero N] [NeZero M] in
theorem direction (e : SpatialEdge N M) (i : Fin 3) (q : ℍ) :
    R.link e (Atlas.gen i * q) =
      ∑ j, rotation (R.basis e.1) i j • (Atlas.gen j * R.link e q) :=
  rotate_direction _ _ _ _

omit [NeZero N] [NeZero M] in
theorem basis_map (Y : State N M) (e : SpatialEdge N M) (i : Fin 3) :
    R.transform (basisAt Y (R.edge e) i) =
      ∑ j, rotation (R.basis e.1) i j • basisAt (R.act Y) e j := by
  funext k
  rw [transform_apply,Finset.sum_apply]
  by_cases b : k = e
  · subst k
    simp only [basisAt,ite_true,Pi.smul_apply,← transform_actual,transform_apply,direction]
  have n := R.edge.injective.ne b
  simp only [basisAt,ite_eq_right n,ite_eq_right b,map_zero,Pi.smul_apply,smul_zero,sum_const_zero]

def targetLinear : RealField N M →ₗ[ℝ] Input N M where
  toFun z := (0, liftField z, 0)
  map_add' _ _ := by simp only [map_add,Prod.mk_add_mk,add_zero]
  map_smul' _ _ := by simp only [map_smul,Prod.smul_mk,smul_zero,RingHom.id_apply]

omit [NeZero N] [NeZero M] in
theorem target_basis (X Y : State N M) (s : ℝ) (e : SpatialEdge N M) (i : Fin 3) :
    targetLinear (basisAt Y e i) = basisC e i (stateData X Y s) :=
  (basisC_state X Y s e i).symm

theorem turned (X Y : State N M) (s : ℝ) (e : SpatialEdge N M) (i : Fin 3) :
    HasDerivAt (fun t => stateData (R.act X) (R.act (turnAt (R.edge e) i t Y)) s)
      (∑ j, rotation (R.basis e.1) i j • basisC e j (stateData (R.act X) (R.act Y) s)) 0 := by
  have v := R.transform.hasFDerivAt.comp_hasDerivAt (0:ℝ) (vary_deriv Y (R.edge e) i)
  have p : HasDerivAt (fun t => actual (R.act (turnAt (R.edge e) i t Y)))
      (R.transform (basisAt Y (R.edge e) i)) 0 := by
    simpa only [Function.comp_def,vary,transform_actual] using v
  have d := liftField.hasFDerivAt.comp_hasDerivAt (0:ℝ) p
  have h : HasDerivAt (fun t => stateData (R.act X) (R.act (turnAt (R.edge e) i t Y)) s)
      (targetLinear (R.transform (basisAt Y (R.edge e) i))) 0 :=
    (hasDerivAt_const (0:ℝ) (liftField (actual (R.act X)))).prodMk
      (d.prodMk (hasDerivAt_const (0:ℝ) (weights (uniform N M (s^2)))))
  rw [basis_map,map_sum] at h
  simpa only [map_smul,← target_basis] using h

end FrameShift

end KSVacuum.Physical.MicroEuler
