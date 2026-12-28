import KSVacuum.FixedPerturbation

/-!
# Exact derivative of the complete residual-coordinate map
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

variable (U : Config N) (i : Generator N)

open Linear

def drift (v : Site) := primitive hn ((1/2:ℝ) • velocity hn U i) v

def left (v : Site) (j : Axis) := drift hn U i v + (1/2:ℝ) • velocity hn U i v j

def right (v : Site) (j : Axis) := -drift hn U i (move v j 1)

def logSpeed (j : Free N) :=
  let v := liftSite j.val.1
  let q := reprQ (Haar.fix hn U j)
  fderiv ℝ read q (speed (left hn U i v j.val.2) (right hn U i v j.val.2) q)

def motion : Residual N := WithLp.toLp 2 fun j => logSpeed hn U i j.1 j.2

def coord (U : Config N) : Residual N := Atlas.logArray (Haar.fix hn U)

theorem left_right (v : Site) (j : Axis) :
    left hn U i v j + right hn U i v j = (1/2:ℝ) • treeMap hn (velocity hn U i) v j := by
  have d := treeMap_apply hn ((1/2:ℝ) • velocity hn U i) v j
  rw [map_smul,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply] at d
  rw [d,sub_eq_add_neg]
  rfl

theorem logSpeed_deriv (e : Free N) :
    HasDerivAt (fun t => Atlas.angle (Haar.fix hn (shift hn i t U) e)) (logSpeed hn U i e) 0 := by
  let v := liftSite e.val.1
  let j := e.val.2
  have k (w : Site) : Variation (fun t => tree hn (kicks hn U i t) w) (drift hn U i w) :=
    (kicks_varies hn U i).on_connector 0 _
  have l : Variation (fun t => tree hn (kicks hn U i t) v * kicks hn U i t v j)
      (left hn U i v j) := (k v).mul (kicks_varies hn U i v j)
  have r := (k (move v j 1)).reverse
  have t := speed_at l r (reprQ (Haar.fix hn U e))
  refine t.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => ?_)
  change read (reprQ (Haar.fix hn (shift hn i a U) e)) =
    read (_ * reprQ (Haar.fix hn U e) * _)
  rw [fixed_at,fixed_shift,fixed_at]

theorem motion_deriv : HasDerivAt (fun t => coord hn (shift hn i t U)) (motion hn U i) 0 := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Label N => ℝ)).symm
  have k : HasDerivAt (fun t => (coord hn (shift hn i t U)).ofLp) (motion hn U i).ofLp 0 :=
    hasDerivAt_pi.mpr fun j => (hasDerivAt_pi.mp (logSpeed_deriv hn U i j.1)) j.2
  exact L.hasFDerivAt.comp_hasDerivAt 0 k

end KSVacuum.Physical.Slice
