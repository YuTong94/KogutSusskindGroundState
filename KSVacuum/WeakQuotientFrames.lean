import KSVacuum.WeakQuotientLabels

/-!
# Unit-Jacobian changes of local frame for the reserved variables
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume

open scoped ENNReal

namespace Star
variable {I : Type} [Fintype I]

structure Frames (I : Type) [Fintype I] where
  change : Batch I ≃ᵐ Batch I
  add : ∀ x y, change (x+y) = change x + change y
  law : MeasurePreserving change volume volume

namespace Frames

def trivial (I : Type) [Fintype I] : Frames I where
  change := .refl _
  add _ _ := rfl
  law := MeasurePreserving.id _

theorem zero (q : Frames I) : q.change 0 = 0 := by
  have e := q.add 0 0
  rw [add_zero] at e
  exact (left_eq_add.mp e)

theorem inverse_add (q : Frames I) (u v : Batch I) :
    q.change.symm (u+v) = q.change.symm u + q.change.symm v := by
  apply q.change.injective
  rw [q.add,MeasurableEquiv.apply_symm_apply,MeasurableEquiv.apply_symm_apply,
    MeasurableEquiv.apply_symm_apply]

def inverse (q : Frames I) : Frames I where
  change := q.change.symm
  add := q.inverse_add
  law := q.law.symm q.change

end Frames
end Star

end KSVacuum.QuotientVolume
