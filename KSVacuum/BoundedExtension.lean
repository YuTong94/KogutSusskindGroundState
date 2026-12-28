import KSVacuum.VariationExtension

/-!
# A uniform one-coordinate bound for an extension from a compact image
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

theorem Variation.extension (h : Variation S L V) (c : IsCompact S) (n : S.Nonempty) :
    ∃ W, Potential L W ∧ (∃ B, ∀ x, |W x| ≤ B) ∧ Set.EqOn W V S := by
  obtain ⟨x,hx,p⟩ := c.exists_isMaxOn n h.lipschitz.continuousOn.abs
  have v : ∀ y ∈ S, |V y| ≤ |V x| := fun _ hy => p hy
  exact ⟨_,h.potential n v,⟨_,h.bounded n v⟩,h.agrees v⟩

end KSVacuum.Perturbed
