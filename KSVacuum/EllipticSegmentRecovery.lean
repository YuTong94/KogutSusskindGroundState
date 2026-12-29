import KSVacuum.EllipticSegmentEquality

/-!
# Attaining a segment with arbitrary child temporal sum
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {P D : Slice N} {s : ℝ} {Z : Finset (Site N)}
namespace Segment
variable (B : Segment k r c Q U)

variable (P : Slice N) (v : Nodes N)

def fieldAt (t : ℝ) := B.X t - G r 0 N (v + t • step Q P)
def speedAt (t : ℝ) := B.V t - G r 0 N (step Q P)

theorem fieldAt_ac : AbsolutelyContinuousOnInterval (B.fieldAt P v) 0 1 := by
  have h : AbsolutelyContinuousOnInterval (fun t => v + t • step Q P) 0 1 :=
    ac_of_derivative (G := fun _ => step Q P)
      (fun t => (TimeProfile.linear_derivative (step Q P) t).const_add v) continuous_const
  exact B.X_ac.sub
    ((G r 0 N).toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval h)

theorem fieldAt_deriv (t : ℝ) : HasDerivAt (B.fieldAt P v) (B.speedAt P t) t :=
  (B.X_deriv t).fun_sub (apply_deriv _
    ((TimeProfile.linear_derivative (step Q P) t).const_add v))

theorem recovery_E (t : ℝ) (i : Fin 3) :
    component i N (B.speedAt P t) - difference r i N (component 2 N P.field) =
      (B.width:ℂ) • B.E i t := by
  rw [← B.E_eq,speedAt,map_sub]
  have e : component i N (G r 0 N (step Q P)) = difference r i N (component 2 N Q.field) -
      difference r i N (component 2 N P.field) := map_sub (difference r i N) _ _
  rw [e]
  abel

theorem recovery_power (t : ℝ) :
    trialPower r c P (B.fieldAt P v) (B.speedAt P) t = B.power univ t := by
  have a := B.power_eq univ t
  simp only [cut_univ] at a
  rw [trialPower,B.recovery_E,B.recovery_E,fieldAt,map_sub,curl_gradient,sub_zero,B.M_eq]
  exact a

def recover (left : Vanishes (B.fieldAt P v 0 - P.field))
    (right : Vanishes (B.fieldAt P v 1 - D.field)) : Trial r c P D where
  X := B.fieldAt P v
  V := B.speedAt P
  ac := B.fieldAt_ac P v
  deriv := Eventually.of_forall fun t _ => B.fieldAt_deriv P v t
  left := left
  right := right
  finite := by
    rw [funext (B.recovery_power P v)]
    exact (B.power_continuous univ).intervalIntegrable _ _

theorem recover_value (left : Vanishes (B.fieldAt P v 0 - P.field))
    (right : Vanishes (B.fieldAt P v 1 - D.field)) :
    (B.recover P v left right).value = B.portion univ := by
  simp only [Trial.value,recover,recovery_power,portion]

theorem recover_gap (left : Vanishes (B.fieldAt P v 0 - P.field))
    (right : Vanishes (B.fieldAt P v 1 - D.field)) :
    B.gap (B.recover P v left right) v = 0 := by
  funext t
  simp only [gap,recover,fieldAt,sub_add_cancel,sub_self,Pi.zero_apply]

end Segment

end KSVacuum.Uneven.Slab.Elliptic
