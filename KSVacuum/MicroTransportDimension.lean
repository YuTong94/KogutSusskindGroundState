import KSVacuum.MicroTransportDiagonal
import KSVacuum.MicroTransportRotation
import KSVacuum.MicroTransportMomentum

/-!
# The precise diagonal divergence in the first transport equation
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

theorem diagonal_near (u : Short r) (X : State N M) :
    Near r (actual X) (actual X) 0 := by
  refine ⟨u.toSmall,actual_unit _,actual_unit _,?_,?_⟩
  · rw [sub_self,norm_zero,mul_zero]
    exact div_pos u.pos (by norm_num)
  rw [norm_zero]
  exact pow_pos u.pos _

theorem momentumC_deriv_diag (u : Short r) (X : State N M) (e : SpatialEdge N M) (i : Fin 3) :
    angularC e i (momentumC r e i) (stateData X X 0) = 1 := by
  have a := diagonal_near u X
  have v : Near r (actual X) (actual X) (uniform N M ((0:ℝ)^2)) := by
    simpa only [sq,zero_mul] using (show Near r (actual X) (actual X) (uniform N M 0) from a)
  have b : ContDiffAt ℂ ∞ (momentumC r e i) (stateData X X 0) :=
    momentumC_smooth u.toSmall v.domain _ _
  have d : HasDerivAt (fun t : ℝ => momentumC r e i (stateData X (turnAt e i t X) 0))
      (1:ℂ) 0 := by
    have k : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
    apply k.congr_of_eventuallyEq
    filter_upwards [a.rotations e i,sigma_gradient_turn X e i] with t ht hb
    rw [momentumC_free (Y := turnAt e i t X) ht u,hb]
  exact (angularC_deriv b e i).unique d

def divergenceC (r : ℝ) : Source N M :=
  fun x => ∑ e, ∑ i, angularC e i (momentumC r e i) x

def dimension (N M : ℕ) [NeZero N] [NeZero M] : ℝ :=
  3 * (Fintype.card (SpatialEdge N M):ℝ)

theorem divergence_diag (u : Short r) (X : State N M) :
    divergenceC r (stateData X X 0) = (dimension N M : ℂ) := by
  simp [divergenceC,momentumC_deriv_diag u,dimension,mul_comm]

end KSVacuum.Physical.MicroEuler
