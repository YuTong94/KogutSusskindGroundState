import KSVacuum.MicroQuadraticForce
import KSVacuum.MicroQuadraticBranch
import KSVacuum.MicroQuadraticUnique

/-!
# The differentiated trajectory solves the linear boundary problem in each color
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

variable {c : ℝ} {a b : RealField N M} {p w : ℝ → RealPath N M}
  {P W Z : RealPath N M} (v : Variation c a b p w P W Z)
include v

theorem Variation.path_imaginary (t : I) (e : SpatialEdge N M) : (P t e).re = 0 := by
  have k := edge_variation v.dp t e
  have y : HasDerivAt (fun x => ⟪p x t e,p x t e⟫) 0 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq (v.sphere.mono fun x h => by
      simp only [real_inner_self_eq_norm_sq,h t e,one_pow])
  have r := (k.inner ℝ k).unique y
  rw [v.initial] at r
  change ⟪(1:ℍ),P t e⟫ + ⟪P t e,(1:ℍ)⟫ = 0 at r
  rw [real_inner_comm (P t e) (1:ℍ),Quaternion.inner_def,star_one,mul_one] at r
  linarith only [r]

theorem Variation.speed_imaginary (t : I) (e : SpatialEdge N M) : (W t e).re = 0 := by
  have y : HasDerivAt (fun x => ⟪p x t e,w x t e⟫) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (v.tangent.mono fun _ h => h t e)
  have r := ((edge_variation v.dp t e).inner ℝ (edge_variation v.dw t e)).unique y
  rw [v.initial,v.velocity] at r
  change ⟪(1:ℍ),W t e⟫ + ⟪P t e,(0:ℍ)⟫ = 0 at r
  rw [inner_zero_right,add_zero,real_inner_comm (W t e) (1:ℍ),Quaternion.inner_def,star_one,mul_one] at r
  exact r

theorem Variation.balance (i : Fin 3) :
    LinearBoundary c (colorField i a) (colorField i b)
      (post (colorField i) P) (post (colorField i) W) (post (colorField i) Z) := by
  refine ⟨congrArg (colorField i) v.first,congrArg (colorField i) v.last,
    v.path.map _,v.equation.map _,fun t e => ?_⟩
  have j := edge_variation v.dz t e
  simp only [realForce_apply] at j
  exact ambient_derivative (eval_variation v.dp t) (eval_variation v.dw t)
    (by rw [v.initial]; rfl) (by rw [v.velocity]; rfl) c e (Z t e) j i

end KSVacuum.Physical.MicroEuler
