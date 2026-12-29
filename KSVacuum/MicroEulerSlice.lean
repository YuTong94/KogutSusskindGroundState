import KSVacuum.MicroEulerInvariant
import KSVacuum.MicroEulerLinks

/-!
# Retraction to real fields and the closed space of real-valued paths
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ}

def projectQ : Biquat →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q : Biquat => (⟨q.re.re,q.imI.re,q.imJ.re,q.imK.re⟩ : ℍ)
      map_add' := fun _ _ => rfl
      map_smul' := fun t q => by
        rw [← Complex.coe_smul]
        ext <;> simp }

theorem projectQ_include (q : ℍ) : projectQ (includeQ q) = q := rfl

abbrev RealField (N M : ℕ) := SpatialEdge N M → ℍ

abbrev RealPath (N M : ℕ) := C(I,RealField N M)

abbrev Charges (N M : ℕ) := SpatialSite N M → ℝ

def weights (s : Charges N M) : Weight N M := fun x => (s x : ℂ)

def liftField : RealField N M →L[ℝ] Field N M :=
  ContinuousLinearMap.pi fun e => embedL.comp (ContinuousLinearMap.proj e)

def dropField : Field N M →L[ℝ] RealField N M :=
  ContinuousLinearMap.pi fun e => projectQ.comp (ContinuousLinearMap.proj e)

theorem liftField_apply (a : RealField N M) (e : SpatialEdge N M) :
    liftField a e = includeQ (a e) := rfl

theorem dropField_apply (a : Field N M) (e : SpatialEdge N M) :
    dropField a e = projectQ (a e) := rfl

theorem drop_lift (a : RealField N M) : dropField (liftField a) = a := rfl

variable [NeZero N] [NeZero M]

theorem lift_norm (a : RealField N M) : ‖liftField a‖ ≤ ‖embedL‖ * ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e =>
    (embedL.le_opNorm (a e)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm a e)
      (norm_nonneg _))

theorem drop_norm (a : Field N M) : ‖dropField a‖ ≤ ‖projectQ‖ * ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e =>
    (projectQ.le_opNorm (a e)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm a e)
      (norm_nonneg _))

theorem path_drop (a : Path N M) : ‖post dropField a‖ ≤ ‖projectQ‖ * ‖a‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
    (drop_norm (a t)).trans (mul_le_mul_of_nonneg_left (a.norm_coe_le_norm t)
      (norm_nonneg projectQ))

theorem lift_range_closed : IsClosed (Set.range (post (liftField (N := N) (M := M)))) := by
  have e : Set.range (post (liftField (N := N) (M := M))) =
      {x | post liftField (post dropField x) = x} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      rfl
    exact fun h => ⟨_,h⟩
  rw [e]
  have h : Continuous fun x : Path N M => post liftField (post dropField x) :=
    (post (liftField (N := N) (M := M))).continuous.comp
      (post (dropField (N := N) (M := M))).continuous
  exact isClosed_eq h continuous_id

end KSVacuum.Physical.MicroEuler
