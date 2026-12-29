import KSVacuum.MicroQuadraticRoot

/-!
# Translations and endpoint frame rotations as a common action on spatial fields
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

/-- Translation of the input plane followed by a change of vertex frames
on the output plane, using the same convention as `Rect.changeFrame`. -/
structure FrameShift (N M : ℕ) where
  shift : SpatialSite N M
  basis : SpatialSite N M → GroupQ

namespace FrameShift

def rotateQ (g h : GroupQ) : ℍ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => reprQ g⁻¹ * q * reprQ h
      map_add' := fun a b => by rw [mul_add,add_mul]
      map_smul' := fun t q => by rw [mul_smul_comm,smul_mul_assoc]; rfl }

theorem rotate_apply (g h : GroupQ) (a : ℍ) :
    rotateQ g h a = reprQ g⁻¹ * a * reprQ h := rfl

theorem rotate_mul (g h k : GroupQ) (a b : ℍ) :
    rotateQ g h a * rotateQ h k b = rotateQ g k (a*b) := by
  simp only [rotate_apply,mul_assoc]
  rw [← mul_assoc (reprQ h),← map_mul,mul_inv_cancel,map_one,one_mul]

theorem rotate_star (g h : GroupQ) (a : ℍ) :
    star (rotateQ g h a) = rotateQ h g (star a) := by
  have j (q : GroupQ) : star (reprQ q) = reprQ q⁻¹ := rfl
  simp only [rotate_apply,star_mul,j,inv_inv,mul_assoc]

theorem rotate_norm (g h : GroupQ) (a : ℍ) : ‖rotateQ g h a‖ = ‖a‖ := by
  rw [rotate_apply,norm_mul,norm_mul,repr_unit,repr_unit,one_mul,mul_one]

theorem rotate_inner (g h : GroupQ) (a b : ℍ) :
    ⟪rotateQ g h a,rotateQ g h b⟫ = ⟪a,b⟫ := by
  have j := rotate_norm g h (a-b)
  rw [map_sub] at j
  have k := congrArg (fun x : ℝ => x^2) j
  simp only [norm_sub_sq_real,rotate_norm] at k
  linarith only [k]

variable (R : FrameShift N M)

def edge : Equiv.Perm (SpatialEdge N M) :=
  (Equiv.addRight R.shift).prodCongr (Equiv.refl Axis)

omit [NeZero N] [NeZero M] in
theorem edge_apply (e : SpatialEdge N M) : R.edge e = (e.1+R.shift,e.2) := rfl

def link (e : SpatialEdge N M) := rotateQ (R.basis e.1) (R.basis (e.1 + spatialStep e.2))

def act (A : State N M) : State N M :=
  fun e => (R.basis e.1)⁻¹ * A (R.edge e) * R.basis (e.1 + spatialStep e.2)

def transform : RealField N M →L[ℝ] RealField N M :=
  ContinuousLinearMap.pi fun e => (R.link e).comp (ContinuousLinearMap.proj (R.edge e))

omit [NeZero N] [NeZero M]

theorem transform_apply (A : RealField N M) (e : SpatialEdge N M) :
    R.transform A e = R.link e (A (R.edge e)) := rfl

theorem transform_actual (A : State N M) : R.transform (actual A) = actual (R.act A) := by
  funext e
  simp only [transform_apply,link,rotate_apply,act,actual,Function.comp_apply,map_mul]

end FrameShift

end KSVacuum.Physical.MicroEuler
