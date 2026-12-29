import KSVacuum.EllipticSegmentWork

/-!
# Comparison with any child path and telescoping of the temporal corrections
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

variable (A : Trial r c P D) (v : Nodes N)

def step (Q P : Slice N) := component 2 N Q.field - component 2 N P.field

def gap (v : Nodes N) (t : ℝ) :=
  A.X t + G r 0 N (v + t • step Q P) - B.X t

def change (t : ℝ) := A.V t + G r 0 N (step Q P) - B.V t

theorem gap_ac : AbsolutelyContinuousOnInterval (B.gap A v) 0 1 := by
  have h : AbsolutelyContinuousOnInterval (fun t => v + t • step Q P) 0 1 :=
    ac_of_derivative (G := fun _ => step Q P)
      (fun t => (TimeProfile.linear_derivative (step Q P) t).const_add v) continuous_const
  exact (A.ac.add
    ((G r 0 N).toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval h)).sub B.X_ac

theorem gap_deriv : AlmostDeriv (B.gap A v) (B.change A) := by
  filter_upwards [A.deriv] with t d h
  exact ((d h).fun_add (apply_deriv _
    ((TimeProfile.linear_derivative (step Q P) t).const_add v))).fun_sub (B.X_deriv t)

theorem electric (i : Fin 3) (t : ℝ) :
    component i N (A.V t) - difference r i N (component 2 N P.field) =
      component i N (B.change A t) + (B.width:ℂ) • B.E i t := by
  rw [← B.E_eq,change,map_sub,map_add]
  have e : component i N (G r 0 N (step Q P)) = difference r i N (component 2 N Q.field) -
      difference r i N (component 2 N P.field) := map_sub (difference r i N) _ _
  rw [e]
  abel

theorem magnetic_eq (t : ℝ) :
    magneticCurl r N (A.X t) = magneticCurl r N (B.gap A v t) + (B.width:ℂ) • B.M t := by
  rw [gap,map_sub,map_add,curl_gradient,add_zero,B.M_eq,sub_add_cancel]

def boundary (k r : ℕ) (c t : ℝ) (Q U P : Slice N) (v : Nodes N) :=
  testWork k c Q U (fun s => P.field + G r 0 N v - path k c s Q U) t

theorem begin_work : B.work (B.gap A v) 0 = boundary k r c B.start Q U P v := by
  have l := A.left
  simp only [Vanishes,map_sub,sub_eq_zero] at l
  simp only [work,gap,E,X,B.time_zero,boundary,testWork,pair2,tangent,map_sub,map_add,l.1,l.2,
    zero_smul,add_zero,speed]

theorem end_work : B.work (B.gap A v) 1 =
    boundary k r c (B.start+B.width) Q U D (v + step Q P) := by
  have l := A.right
  simp only [Vanishes,map_sub,sub_eq_zero] at l
  simp only [work,gap,E,X,B.time_one,boundary,testWork,pair2,tangent,map_sub,map_add,l.1,l.2,
    one_smul,speed]

end Segment

end KSVacuum.Uneven.Slab.Elliptic
