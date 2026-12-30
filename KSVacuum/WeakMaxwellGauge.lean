import KSVacuum.WeakMaxwellGrowth
import KSVacuum.WeakMaxwellCharges

/-!
# The twisted energy is invariant on the quotient gauge fibres
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Haar.Forest.Rect.TreeChart.Twisted
open KSVacuum.QuotientVolume.Interval Weak.TerminalChart
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
open Physical.PW.Micro Oscillator.Colour KSVacuum.QuotientVolume.Circle
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable (Ω : GroupQ) (u : Parameters N S)
open Haar.Forest.Rect
variable (t x y : ℤ)
variable {r : ℕ} {g f : Uneven.AxisMap r} {c γ J L : ℝ} {D : Responses g f c}

theorem shifted_component (A : Circle.Data N S) (a : Fin 3) :
    component (unfoldField Ω (fromCircle (A +
      Circle.shift (NeZero.pos N) (finRotate S) (seamAction Ω) u))) a =
    component (unfoldField Ω (fromCircle A)) a - Energy.Flow.gradient (gaugeScalar Ω u a) := by
  rw [fromCircle_add,unfold_add]
  change component (_ + unfoldField Ω (gaugeLinks Ω u)) a = _
  rw [gauge_lift]
  funext e
  simp only [component_coord,Pi.sub_apply,Pi.add_apply,difference,Energy.Flow.gradient,
    gaugeScalar,map_add,map_sub]
  push_cast
  ring

theorem gauge_total (s : Valid D N N) (A : Circle.Data N S) :
    total D Ω (fromCircle (A + Circle.shift (NeZero.pos N) (finRotate S)
        (seamAction Ω) u)) = total D Ω (fromCircle A) := by
  obtain ⟨_,_,_,h,p⟩ := s.1
  unfold TreeChart.Twisted.total bill charge
  refine sum_congr rfl fun v _ => sum_congr rfl fun a _ => ?_
  rw [shifted_component]
  exact h.tree_value p (component_bound (unfold_norm Ω (fromCircle A)) a)
    (gauge_growth Ω u a) _

theorem section_total (s : Valid D N N) (A : Circle.Data N S) :
    total D Ω (fromCircle (Circle.representative (NeZero.pos N)
      (Circle.sections (NeZero.pos N) (finRotate S) (seamAction Ω) A).2)) =
      total D Ω (fromCircle A) := by
  obtain ⟨⟨w,z⟩,rfl⟩ := (Circle.sections (NeZero.pos N) (finRotate S)
    (seamAction Ω)).symm.surjective A
  rw [MeasurableEquiv.apply_symm_apply,Circle.sections_inverse,gauge_total Ω w s]

end KSVacuum.QuotientVolume.Torus
