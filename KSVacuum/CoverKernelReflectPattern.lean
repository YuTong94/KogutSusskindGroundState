import KSVacuum.CoverKernelReflectGap
import KSVacuum.CoverKernelReflectAcross

/-!
# Marked intervals with individual orientations and elementary unmarked gaps
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

def width (w : ℕ) : Option Bool → ℕ
  | none => 0
  | some _ => w

variable {N M w : ℕ}

def orient (o : Option Bool) (F : Strip N M w → ℝ) : Strip N M (width w o) → ℝ :=
  match o with
  | none => fun _ => 1
  | some false => F
  | some true => F ∘ reverseStrip

theorem BoundedMark.orient {F : Strip N M w → ℝ} (h : BoundedMark F) (o : Option Bool) :
    BoundedMark (MicroSlice.orient o F) := by
  rcases o with _|(_|_)
  · exact BoundedMark.one
  · exact h
  exact h.comp reverse_measurable

theorem Across.orient_read {n m : ℕ} (S : Across N M n m) (o : Option Bool)
    (F : Strip n m w → ℝ) :
    (orient o F ∘ S.read) = orient o (F ∘ S.read) := by
  rcases o with _|(_|_)
  · rfl
  · rfl
  funext z
  exact congrArg F (S.reverse z).symm

variable {J : ℕ} [NeZero J] (r : ZMod J → Option Bool)

def occupied := univ.filter (fun i => (r i).isSome)

theorem occupied_iff (i : ZMod J) : i ∈ occupied r ↔ (r i).isSome = true := by
  simp [occupied]

variable [NeZero N] [NeZero M] {K : Layer N M → Layer N M → ℝ}
  (h : PlaneKernel K) (F : Strip N M w → ℝ)

include h in
theorem occupied_kernel (i : ZMod J) (e : i ∈ occupied r) :
    stripKernel K (orient (r i) F) = stripKernel K F ∨
      stripKernel K (orient (r i) F) = Function.swap (stripKernel K F) := by
  rw [occupied_iff] at e
  generalize r i = b at e ⊢
  rcases b with _|(_|_)
  · contradiction
  · exact Or.inl rfl
  exact Or.inr (strip_kernel_rev h.flip h.invariant F)

include h in
theorem vacant_kernel (i : ZMod J) (e : i ∉ occupied r) :
    stripKernel K (orient (r i) F) = transfer K := by
  rw [occupied_iff] at e
  generalize r i = b at e ⊢
  cases b
  · exact empty_strip h.kernel.mark
  exact (e rfl).elim

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
