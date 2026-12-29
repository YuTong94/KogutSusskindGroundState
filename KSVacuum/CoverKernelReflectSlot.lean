import KSVacuum.CoverKernelReflectStrip

/-!
# Arbitrary disjoint families of translated or reflected physical strips
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M T w : ℕ}

def stripAt (w : ℕ) (x : ZMod T) (U : Edge N M T → GroupQ) : Strip N M w :=
  (fun j => plane U (x + ↑j.val),fun j => normal U (x + ↑j.val))

def slot {I : Type} [Fintype I] (x : I → ZMod T) (r : I → Bool)
    (F : Strip N M w → ℝ) (U : Edge N M T → GroupQ) :=
  ∏ i, F (if r i then reverseStrip (stripAt w (x i) U) else stripAt w (x i) U)

theorem stripAt_measurable (x : ZMod T) :
    Measurable (@stripAt N M T w x) := by
  unfold stripAt plane normal
  fun_prop

theorem slot_bounded {I : Type} [Fintype I] (x : I → ZMod T) (r : I → Bool)
    {F : Strip N M w → ℝ} (h : BoundedMark F) : BoundedMark (slot x r F) := by
  unfold slot
  apply BoundedMark.product
  intro i
  cases e : r i
  · exact h.comp (stripAt_measurable _)
  exact h.comp (reverse_measurable.comp (stripAt_measurable _))

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
