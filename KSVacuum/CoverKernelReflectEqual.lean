import KSVacuum.CoverKernelReflectMarked
import KSVacuum.CoverKernelReflectReverse
import KSVacuum.CoverKernelReflectPlaneKernel
import KSVacuum.RegularUpperHolderEqual

/-!
# Equal-width chessboard inequality on physical strips
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M T m w : ℕ} {K : Layer N M → Layer N M → ℝ}

def alternate (F : Strip N M w → ℝ) (i : ZMod (2*m)) :=
  if Even i.val then F else F ∘ reverseStrip

theorem BoundedMark.alternate {F : Strip N M w → ℝ} (h : BoundedMark F) (i : ZMod (2*m)) :
    BoundedMark (MicroSlice.alternate F i) := by
  unfold MicroSlice.alternate
  split
  · exact h
  exact h.comp reverse_measurable

variable [NeZero N] [NeZero M] [NeZero T] [NeZero m]
  (D : Cut T (2*m) (fun _ => w)) (p : PlaneKernel K)

include p

theorem Cut.alternating_mass (F : Strip N M w → ℝ) (h : BoundedMark F) :
    markedMass K (D.test (alternate F)) =
      repeated (planeLaw N M) m (stripKernel K F) := by
  rw [D.marked_cycle _ p.kernel.mark (fun i => h.alternate i),repeated]
  apply congrArg (cycle (planeLaw N M) (2*m))
  funext i
  unfold reflected alternate
  split
  · rfl
  exact strip_kernel_rev p.flip p.invariant F

theorem Cut.equal (F : ZMod (2*m) → Strip N M w → ℝ) (h : ∀ i, BoundedMark (F i)) :
    markedMass K (D.test F) ≤
      ∏ i, markedMass K (D.test (alternate (F i))) ^ (1/((2*m:ℕ):ℝ)) := by
  have e (i) := D.alternating_mass p (F i) (h i)
  rw [D.marked_cycle _ p.kernel.mark h]
  simp_rw [e]
  exact equal_cycle (planeLaw N M) m (fun i => strip_mark p.kernel.mark (h i))

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
