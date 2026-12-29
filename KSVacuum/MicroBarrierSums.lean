import KSVacuum.MicroBarrierClock

/-!
# Time and angular derivatives through finite transport sums
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I J : Type} {U : J → Profile I} {s : ℝ} {Y : LinkField I}

theorem SmoothAt.sum (S : Finset J) (h : ∀ i ∈ S, SmoothAt (U i) s Y) :
    SmoothAt (fun t X => ∑ i ∈ S, U i t X) s Y := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using SmoothAt.const (s := s) (Y := Y) 0
  | @insert j T hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem RegularAt.sum (S : Finset J) (h : ∀ i ∈ S, RegularAt (U i) s Y) :
    RegularAt (fun t X => ∑ i ∈ S, U i t X) s Y := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using RegularAt.const (s := s) (Y := Y) 0
  | @insert j T hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem speed_sum (S : Finset J) (h : ∀ i ∈ S, RegularAt (U i) s Y) :
    speed (fun t X => ∑ i ∈ S, U i t X) s Y = ∑ i ∈ S, speed (U i) s Y := by
  induction S using Finset.induction_on with
  | empty => simp [speed]
  | @insert j T hj ih =>
    have a := fun i hi => h i (mem_insert_of_mem (b := j) (s := T) hi)
    simp only [sum_insert hj,(h j (mem_insert_self ..)).speed_add (RegularAt.sum T a),ih a]

theorem grad_sum (S : Finset J) (h : ∀ j ∈ S, RegularAt (U j) s Y) (e : I) (i : Fin 3) :
    grad e i (fun t X => ∑ j ∈ S, U j t X) s Y = ∑ j ∈ S, grad e i (U j) s Y := by
  induction S using Finset.induction_on with
  | empty => simp [grad,diff]
  | @insert j T hj ih =>
    have a := fun i hi => h i (mem_insert_of_mem (b := j) (s := T) hi)
    simp only [sum_insert hj,(h j (mem_insert_self ..)).grad_add (RegularAt.sum T a),ih a]

theorem second_sum (S : Finset J) (h : ∀ j ∈ S, RegularAt (U j) s Y) (e : I) (i : Fin 3) :
    grad e i (grad e i (fun t X => ∑ j ∈ S, U j t X)) s Y =
      ∑ j ∈ S, grad e i (grad e i (U j)) s Y := by
  induction S using Finset.induction_on with
  | empty => simp [grad,diff]
  | @insert j T hj ih =>
    have a := fun i hi => h i (mem_insert_of_mem (b := j) (s := T) hi)
    simp only [sum_insert hj,(h j (mem_insert_self ..)).second_add (RegularAt.sum T a),ih a]

end Barrier

end KSVacuum.Physical.PW.Micro
