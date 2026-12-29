import KSVacuum.RegularUpperPressureCycle

/-!
# Bounded nonnegative marks on the two boundary planes of a strip
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice
variable {Ω : Type} [MeasurableSpace Ω] {m : ℕ}

structure Mark (F : Ω → Ω → ℝ) : Prop where
  measurable : Measurable (Function.uncurry F)
  nonneg : ∀ x y, 0 ≤ F x y
  bounded : ∃ C : ℝ, ∀ x y, F x y ≤ C

theorem Mark.flip {F : Ω → Ω → ℝ} (h : Mark F) : Mark (Function.swap F) := by
  obtain ⟨C,c⟩ := h.bounded
  exact ⟨h.measurable.comp measurable_swap,fun x y => h.nonneg y x,
    ⟨C,fun x y => c y x⟩⟩

theorem Kernel.mark [MetricSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
    {F : Ω → Ω → ℝ} (h : Kernel F) : Mark F := by
  obtain ⟨C,c⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  refine ⟨h.continuous.measurable,h.nonneg,C,?_⟩
  intro x y
  exact (le_abs_self _).trans (c (x,y) (Set.mem_univ _))

def reflected (F : Ω → Ω → ℝ) (i : ZMod (2*m)) :=
  if Even i.val then F else Function.swap F

def repeated (μ : Measure Ω) (m : ℕ) [NeZero m] (F : Ω → Ω → ℝ) :=
  cycle μ (2*m) (reflected F)

theorem Mark.reflection {F : Ω → Ω → ℝ} (h : Mark F) (i : ZMod (2*m)) :
    Mark (reflected F i) := by
  unfold reflected
  split
  · exact h
  exact h.flip

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
