import KSVacuum.MicroQuadraticStaple
import KSVacuum.MicroQuadraticOrigin

/-!
# At the trivial field the radial multiplier drops out of the color equation
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

variable {u v : ℝ → RealField N M} {U V : RealField N M}
  (a : HasDerivAt u U 0) (b : HasDerivAt v V 0) (p : u 0 = 1) (q : v 0 = 0)

omit [NeZero N] [NeZero M] in
theorem radial_unit (c : ℝ) (e : SpatialEdge N M) :
    radial (uniform N M (c^2)) 1 0 e = c^2 + c^2 := by
  simp only [radial,incident_unit,uniform,Pi.one_apply,Pi.zero_apply,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_zero,norm_one,one_pow,zero_pow (by decide : 2 ≠ 0),
    mul_one,sub_zero]

include a b p q

omit [NeZero N] [NeZero M] in
theorem ambient_derivative (c : ℝ) (e : SpatialEdge N M) (Z : ℍ)
    (z : HasDerivAt (fun h => ambient (uniform N M (c^2)) (u h) (v h) e) Z 0)
    (i : Fin 3) : shade i Z = curlForce c (colorField i U) e := by
  have f := incident_derivative a p c e
  have m := hasDerivAt_pi.mp a e
  have y := hasDerivAt_pi.mp b e
  obtain ⟨w,r⟩ : ∃ w, HasDerivAt
      (fun t => radial (uniform N M (c^2)) (u t) (v t) e) w 0 :=
    ⟨_,(f.inner ℝ m).sub (y.inner ℝ y)⟩
  have h : Z = radial (uniform N M (c^2)) (u 0) (v 0) e • U e + w • u 0 e -
      incidentD c U e := z.unique ((r.smul m).sub f)
  rw [h,p,q,radial_unit,Pi.one_apply,map_sub,map_add,map_smul,map_smul,shade_one,
    smul_zero,add_zero,shade_force]

end KSVacuum.Physical.MicroEuler
