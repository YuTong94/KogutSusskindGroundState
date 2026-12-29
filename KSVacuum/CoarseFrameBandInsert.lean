import KSVacuum.NeumannHaar

/-!
# Extensions of pinned values and visible gauges to the full coordinate sets
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

open Neumann

variable {I E : Type} [TopologicalSpace E] (p : I → Prop) [DecidablePred p]
  (q : Neumann.Free p → Prop) [DecidablePred q] (b : E)

def insertRight (z : Pins p → E) (i : I) : E := if h : p i then z ⟨i,h⟩ else b

def insertLeft (z : Pins q → E) (i : I) : E :=
  if h : p i then b else insertRight q b z ⟨i,h⟩

omit [TopologicalSpace E] [DecidablePred q] in
theorem insertRight_apply (z : I → E) {i : I} (h : p i) :
    insertRight p b (fun j => z j.val) i = z i := dite_eq_left h

omit [TopologicalSpace E] in
theorem insertLeft_apply (z : I → E) {i : I} (h : ¬p i) (u : q ⟨i,h⟩) :
    insertLeft p q b (fun j => z j.val.val) i = z i := by
  rw [insertLeft,dite_eq_right h]
  exact insertRight_apply q b (fun j => z j.val) u

omit [DecidablePred q] in
theorem insertRight_cont : Continuous (insertRight p b) := by
  refine continuous_pi fun i => ?_
  by_cases h : p i
  · simp only [insertRight,dite_eq_left h]
    exact continuous_apply _
  simp only [insertRight,dite_eq_right h]
  exact continuous_const

theorem insertLeft_cont : Continuous (insertLeft p q b) := by
  refine continuous_pi fun i => ?_
  by_cases h : p i
  · simp only [insertLeft,dite_eq_left h]
    exact continuous_const
  simp only [insertLeft,dite_eq_right h]
  exact (continuous_apply (⟨i,h⟩ : Neumann.Free p)).comp (insertRight_cont q b)

end KSVacuum.Haar.Forest.Rect.Mesh.Band
