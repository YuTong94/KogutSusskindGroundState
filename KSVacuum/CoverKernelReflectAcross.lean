import KSVacuum.CoverKernelReflectEqual

/-!
# Transport of strip marks along a map of transverse fields
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

structure Across (N M n m : ℕ) where
  layer : Layer N M → Layer n m
  frame : Frames N M → Frames n m
  layer_meas : Measurable layer
  frame_meas : Measurable frame
  inv : ∀ g, frame g⁻¹ = (frame g)⁻¹

namespace Across

variable {N M n m T J w : ℕ} (S : Across N M n m)

def read (z : Strip N M w) : Strip n m w := (S.layer ∘ z.1,S.frame ∘ z.2)

theorem measurable : Measurable (fun z : Strip N M w => S.read z) :=
  (measurable_pi_iff.mpr fun j =>
    S.layer_meas.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
    (measurable_pi_iff.mpr fun j =>
      S.frame_meas.comp ((measurable_pi_apply j).comp measurable_snd))

theorem reverse (z : Strip N M w) : S.read (reverseStrip z) = reverseStrip (S.read z) := by
  refine Prod.ext rfl ?_
  funext j
  exact S.inv _

theorem alternate_read (F : Strip n m w → ℝ) (i : ZMod (2*J)) :
    (alternate F i ∘ S.read) = alternate (F ∘ S.read) i := by
  unfold alternate
  split
  · rfl
  funext z
  exact congrArg F (S.reverse z).symm

def Matches (U : Edge N M T → GroupQ) (V : Edge n m T → GroupQ) : Prop :=
  (∀ t, plane V t = S.layer (plane U t)) ∧ (∀ t, normal V t = S.frame (normal U t))

variable {S} {U : Edge N M T → GroupQ} {V : Edge n m T → GroupQ} {W : ZMod J → ℕ}
  (e : S.Matches U V) (D : Cut T J W)

include e in
theorem Matches.strip (i : ZMod J) : D.localStrip i V = S.read (D.localStrip i U) :=
  Prod.ext (funext fun _ => e.1 _) (funext fun _ => e.2 _)

include e in
theorem Matches.test [NeZero J] (F : ∀ i, Strip n m (W i) → ℝ) :
    D.test F V = D.test (fun i => F i ∘ S.read) U :=
  prod_congr rfl fun i _ => congrArg (F i) (e.strip D i)

end Across

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
