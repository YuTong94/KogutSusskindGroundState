import KSVacuum.MicroTransportScaled

/-!
# Weighted time and endpoint directions in the complex characteristic
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}

def timeVector (N M : ℕ) (s : ℝ) : Input N M :=
  (0,0,weights (uniform N M (2*s)))

def spaceVector : RealField N M →L[ℝ] Input N M :=
  (0 : RealField N M →L[ℝ] Field N M).prod
    (liftField.prod (0 : RealField N M →L[ℝ] Weight N M))

omit [NeZero N] [NeZero M] in
theorem spaceVector_apply (w : RealField N M) :
    spaceVector w = (0,liftField w,0) := rfl

theorem state_time_deriv (X Y : State N M) (s : ℝ) :
    HasDerivAt (stateData X Y) (timeVector N M s) s := by
  have b : HasDerivAt (fun t => weights (uniform N M (t^2)))
      (weights (uniform N M (2*s))) s := by
    apply hasDerivAt_pi.mpr
    intro e
    have j : HasDerivAt (fun t : ℝ => t^2) (2*s) s := by simpa using hasDerivAt_pow 2 s
    exact j.ofReal_comp
  exact (hasDerivAt_const s (liftField (actual X))).prodMk
    ((hasDerivAt_const s (liftField (actual Y))).prodMk b)

theorem weight_end (N M : ℕ) (s : ℝ) :
    (2:ℂ) • weights (uniform N M (s^2)) = s • weights (uniform N M (2*s)) := by
  funext e
  simp only [weights,uniform,Pi.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_pow]
  ring

theorem Interior.split_speed (h : Tube r s X Y) :
    trackSpeed r (stateData X Y s) 1 =
      s • timeVector N M s + spaceVector (terminalSpeed r s X Y) := by
  rw [trackSpeed_apply,stateData,spaceVector_apply,timeVector]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · change motion r (physicalInput (actual X) (actual Y) (uniform N M (s^2))) 1 =
      s • (0:Field N M) + liftField (terminalSpeed r s X Y)
    rw [smul_zero,zero_add,← h.toNear.lift_speed,post_apply]
    rfl
  change (2 * (((1:I):ℝ):ℂ)) • weights (uniform N M (s^2)) =
    s • weights (uniform N M (2*s)) + 0
  rw [show ((1:I):ℝ) = 1 from rfl,Complex.ofReal_one,mul_one,add_zero,weight_end]

def component (r s : ℝ) (X Y : State N M) (e : SpatialEdge N M) (i : Fin 3) :=
  4 * ⟪terminalSpeed r s X Y e,Atlas.gen i * actual Y e⟫

theorem Interior.expand_speed (h : Tube r s X Y) :
    trackSpeed r (stateData X Y s) 1 = s • timeVector N M s +
      ∑ e, ∑ i, component r s X Y e i • basisC e i (stateData X Y s) := by
  rw [h.split_speed]
  congr 1
  conv_lhs => rw [← angular_project Y _ (h.toNear.end_orthogonal h.short)]
  simp only [_root_.map_sum,map_smul,spaceVector_apply,basisC_state,component]

end KSVacuum.Physical.MicroEuler
