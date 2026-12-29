import KSVacuum.MicroQuadraticTransport

/-!
# The periodic slab trajectory reaches the transported terminal slice
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

open Uneven.Slab.Elliptic.Exhaustion.Energy
open Haar.Forest.Rect.Mesh.MicroSlice
open scoped ENNReal

variable {T : ℕ} [NeZero T] {c : ℝ}

variable (X : History T N M) (τ : ZMod T)

theorem frame_end (hc : 0 < c) (x : SpatialSite N M) (i : Axis) :
    Flow.trajectory (rectFrame T N M) 1 c 1 X (axis i) (τ,x) =
      X (axis i) (τ + 1,x) := by
  let h : N ∣ N*M := dvd_mul_right ..
  let q : M ∣ N*M := dvd_mul_left ..
  have j := Flow.view_end h q τ.val 1 X (axis_space i) hc
  have l := congrArg Uneven.Slab.Elliptic.Exhaustion.Walk.periodic j
  rw [Flow.view_slice,Flow.view_slice] at l
  have p := congrFun (congrFun l x.1.val) x.2.val
  have g : quotient T N M (τ.val,x.1.val,x.2.val) = (τ,x) := by
    change (((τ.val:ℤ):ZMod T),((x.1.val:ℤ):ZMod N),((x.2.val:ℤ):ZMod M)) = _
    simp
  rw [slice,slice,g,move_at,frame_time] at p
  change _ = X (axis i) (τ+1,x+(0,0)) at p
  exact p.trans (by rw [show ((0:ZMod N),(0:ZMod M)) = 0 by rfl,add_zero])

theorem corrected_one (hc : 0 < c) : corrected X τ c 1 = transportedEnd X τ := by
  have e : fieldSlice (Flow.trajectory (rectFrame T N M) 1 c 1 X) τ =
      fieldSlice X (τ+1) := funext fun i => frame_end X τ hc i.1 i.2
  rw [corrected,one_smul,e,transportedEnd]

end KSVacuum.Physical.MicroEuler
