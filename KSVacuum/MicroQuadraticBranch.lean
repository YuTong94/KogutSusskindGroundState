import KSVacuum.MicroQuadraticOrigin
import KSVacuum.MicroQuadraticJoint

/-!
# Endpoint variations on the joint branch at the trivial field
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

variable {r c : ℝ} {A B : ℝ → RealField N M} {a b : RealField N M}
  {p w : ℝ → RealPath N M} {P W Z : RealPath N M}

/-- Differentiation variable is the size of an endpoint variation.
The unit interval inside each path is the rescaled physical time. -/
structure Variation (c : ℝ) (a b : RealField N M) (p w : ℝ → RealPath N M)
    (P W Z : RealPath N M) : Prop where
  initial : p 0 = 1
  velocity : w 0 = 0
  dp : HasDerivAt p P 0
  dw : HasDerivAt w W 0
  dz : HasDerivAt (fun x => realForce (uniform N M (c^2)) (p x) (w x)) Z 0
  first : P 0 = a
  last : P 1 = b
  path : Rate P W
  equation : Rate W Z
  sphere : ∀ᶠ x in 𝓝 (0:ℝ), ∀ t e, ‖p x t e‖ = 1
  tangent : ∀ᶠ x in 𝓝 (0:ℝ), ∀ t e, ⟪p x t e,w x t e⟫ = 0

structure EndpointCurve (A : ℝ → RealField N M) (a : RealField N M) : Prop where
  start : A 0 = 1
  speed : HasDerivAt A a 0
  unit : ∀ t e, ‖A t e‖ = 1

theorem endpoint_near (u : Short r) (h : 0 < c) (d : c < r)
    (x : EndpointCurve A a) (y : EndpointCurve B b) :
    ∀ᶠ z in 𝓝 (0:ℝ), Near r (A z) (B z) (uniform N M (c^2)) := by
  have v : ContinuousAt (fun t => ‖embedL‖ * ‖B t - A t‖) 0 :=
    continuousAt_const.mul (y.speed.continuousAt.sub x.speed.continuousAt).norm
  have e : ‖embedL‖ * ‖B 0 - A 0‖ < r/4 := by
    rw [x.start,y.start,sub_self,norm_zero,mul_zero]
    exact div_pos u.pos (by norm_num)
  exact (v.eventually (gt_mem_nhds e)).mono fun t q => physical_near u h d (x.unit t) (y.unit t) q

theorem joint_variation (u : Short r) (h : 0 < c) (d : c < r)
    (x : EndpointCurve A a) (y : EndpointCurve B b) :
    ∃ P W Z, Variation c a b (fun t => initialPath r c (A t,B t))
      (fun t => initialSpeed r c (A t,B t)) P W Z := by
  have k := endpoint_near u h d x y
  have m := k.self_of_nhds
  let p := fun t => initialPath r c (A t,B t)
  let w := fun t => initialSpeed r c (A t,B t)
  have j := x.speed.prodMk y.speed
  have ep := (m.initialPath_smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 j
  have ew := (m.initialSpeed_smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 j
  obtain ⟨P,dp⟩ : ∃ P, HasDerivAt p P 0 := ⟨_,ep⟩
  obtain ⟨W,dw⟩ : ∃ W, HasDerivAt w W 0 := ⟨_,ew⟩
  obtain ⟨Z,dz⟩ := force_variation (uniform N M (c^2)) dp dw
  obtain ⟨a₀,b₀⟩ := (near_unit (N := N) (M := M) u h d).constant
  refine ⟨P,W,Z,?_,?_,dp,dw,dz,endpoint_variation dp 0 x.speed
      (k.mono fun _ q => q.solves.first),endpoint_variation dp 1 y.speed
      (k.mono fun _ q => q.solves.last),rate_variation dp dw (k.mono fun _ q => q.solves.path),
      rate_variation dw dz (k.mono fun _ q => q.solves.equation),
      k.mono fun _ q => q.sphere u,k.mono fun _ q => q.solves.path.orthogonal (q.sphere u)⟩
  · rw [x.start,y.start]
    exact a₀
  rw [x.start,y.start]
  exact b₀

end KSVacuum.Physical.MicroEuler
