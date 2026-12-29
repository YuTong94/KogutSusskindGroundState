import KSVacuum.CoverKernelReflectGram
import KSVacuum.MicroHeatConvolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Positive crossing weights for temporal and spatial plaquettes
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

/-- A crossing plaquette is evaluated at the transports along its two sides. -/
structure Crossing where
  val : GroupQ → GroupQ → ℝ
  kernel : Kernel val
  flip : ∀ p q, val p q = val q p
  left : ∀ p q g, val (g*p) (g*q) = val p q
  right : ∀ p q g, val (p*g) (q*g) = val p q

instance : CoeFun Crossing (fun _ => GroupQ → GroupQ → ℝ) := ⟨Crossing.val⟩

variable {t : ℝ}

theorem temporal_gram (h : 0 < t) : Gram (oneLink t) := by
  let w (p) : C(GroupQ,ℝ) := ⟨oneLink (t/2) p,oneLink_left (half_pos h) p⟩
  let f (p) := ContinuousMap.toLp 2 probability ℝ (w p)
  have e (p q : GroupQ) : oneLink t p q = ⟪f p,f q⟫_ℝ := by
    have b := oneLink_add (half_pos h) (half_pos h) p q
    rw [add_halves] at b
    rw [← b,L2.inner_def]
    apply integral_congr_ae
    have a (x) : ⇑(f x) =ᵐ[probability] w x := ContinuousMap.coeFn_toLp _ _
    filter_upwards [a p,a q] with z j k
    rw [j,k,Real.inner_apply]
    simp only [w,ContinuousMap.coe_mk,oneLink_symmetric _ z q]
  rw [show oneLink t = (fun x y => ⟪f x,f y⟫_ℝ) from funext fun x => funext (e x)]
  exact Gram.pairing f

def temporalCross (h : 0 < t) (u : t ≤ 1) : Crossing where
  val := oneLink t
  kernel := ⟨fun p q => (oneLink_pos h u p q).le,oneLink_continuous h,temporal_gram h⟩
  flip := oneLink_symmetric _
  left p q g := by
    rw [oneLink,oneLink,mul_inv_rev,mul_assoc,classAngle_comm g,← mul_assoc,
      inv_mul_cancel_right]
  right p q g := by
    rw [oneLink,oneLink,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

def spatialWeight (t : ℝ) (p q : GroupQ) := exp (-t * dist p q ^ 2)

theorem spatial_gram (p : 0 ≤ t) : Gram (spatialWeight t) := by
  have h := (Gram.pairing (fun x : GroupQ => reprQ x)).scale
    (mul_nonneg zero_le_two p)
  have e (x y : GroupQ) : spatialWeight t x y =
      exp (-2*t) * exp (2*t * ⟪reprQ x,reprQ y⟫_ℝ) := by
    rw [spatialWeight,dist_repr,norm_sub_sq_real,repr_unit,repr_unit,← exp_add]
    congr 1
    ring
  have k : spatialWeight t = fun x y => exp (-2*t) * exp (2*t * ⟪reprQ x,reprQ y⟫_ℝ) :=
    funext fun x => funext (e x)
  rw [k]
  exact h.exponential.scale (exp_pos _).le

def spatialCross (p : 0 ≤ t) : Crossing where
  val := spatialWeight t
  kernel := ⟨fun _ _ => (exp_pos _).le,by unfold uncurry spatialWeight; fun_prop,spatial_gram p⟩
  flip x y := by rw [spatialWeight,spatialWeight,dist_comm]
  left x y g := by rw [spatialWeight,spatialWeight,shift_left]
  right x y g := by rw [spatialWeight,spatialWeight,shift_right]

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
