import KSVacuum.VarianceSymmetryParityGeometry
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The exact input density is measurable and invariant under child frame changes
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d n m l : ℕ} {F : Coefficient d} {G : Entries} {α C : ℝ}

variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K : ℝ}
  {D : Responses g f c} (t : Assignment D γ J K) (q : 0 < γ)

theorem ordered_continuous (x : Vert n m l) (z : Fin 3 → ℤ) : Continuous (ordered x z) :=
  (connector_cont ..).mul (walk_cont ..)

theorem angle_continuous (x : Vert n m l) (z : Fin 3 → ℤ) (i : Fin 3) : Continuous (chi x z i) :=
  continuous_angle.comp (((ordered_continuous x z).mul (continuous_apply (arrive x z,i))).mul
    (ordered_continuous x (advanceAt i z 1)).inv)

theorem contribution_continuous (F : Coefficient d) (v : Energy.Lattice) (I : Slots d) :
    Continuous (fun V : Edge n m l → GroupQ => contribution F v V I) := by
  have a (s : Series.Slot) : Continuous (fun V : Edge n m l → GroupQ => Series.component v V s) :=
    (continuous_apply s.2).comp (angle_continuous _ _ _)
  exact continuous_const.mul (continuous_finsetProd univ fun i _ => a (I i))

variable [NeZero n] [NeZero m] [NeZero l]

theorem evaluate_measurable (F : Coefficient d) (v : Energy.Lattice) :
    Measurable (fun V : Edge n m l → GroupQ => evaluate F v V) :=
  Measurable.tsum (f := fun I (V : Edge n m l → GroupQ) => contribution F v V I)
    (fun I => (contribution_continuous F v I).measurable)

theorem term_measurable (F : Coefficient d) :
    Measurable (fun V : Edge n m l → GroupQ => Series.term F V) :=
  Finset.measurable_fun_sum _ fun x _ => evaluate_measurable F (root x)

include t q

theorem action_measurable (G : Entries) (z : ℝ) :
    Measurable (fun V : Edge n m l → GroupQ => Series.action D G z V) := by
  simp only [Series.action,classicalEnergy,← tensor_term t q]
  refine (measurable_const.mul ((term_measurable _).add (measurable_const.mul ?_))).add ?_
  · exact Finset.measurable_fun_sum _ fun r _ => term_measurable (G 0 r)
  exact Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.mul (Finset.measurable_fun_sum (Icc 2 (10-2*j)) fun r _ => term_measurable (G j r))

theorem activity_measurable (G : Entries) (z : ℝ) :
    Measurable (fun V : Edge n m l → GroupQ => activity D G z V) :=
  (action_measurable t q G z).neg.exp.ennreal_ofReal

theorem activity_invariant (a : Series.Admissible G α C) (p : 0 < α) (s : ClassicalSymmetry G)
    (s₁ : LowerSymmetry G) (z : ℝ) : Invariant (fun V : Edge n m l → GroupQ => activity D G z V) := by
  intro U H
  have e : corrections G z (changeFrame U H) = corrections G z U := by
    refine sum_congr rfl fun j hj => congrArg (_ * ·) (sum_congr rfl fun r hr => ?_)
    have b := s₁ j hj r hr
    rw [mem_Icc] at hj hr
    exact term_frame (a j r (by unfold Local.Listed; omega) (by simp; omega)) p U H b
  simp only [activity,Series.action,e,classical_frame U H a p s t q]

end KSVacuum.Haar.Forest.Rect.Mesh
