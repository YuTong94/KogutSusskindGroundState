import KSVacuum.CoordinateVariation

/-!
# A bounded real extension with the same one-coordinate estimates
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

open Set

def extend (S : Set (I → ℝ)) (V : (I → ℝ) → ℝ) (B L : ℝ) (x : I → ℝ) :=
  min B (⨅ y : S, V y + L*sumDist x y)

variable {B : ℝ}
namespace Variation
variable (h : Variation S L V) (n : S.Nonempty) (v : ∀ y ∈ S, |V y| ≤ B)
include h v

omit [DecidableEq I] in
theorem below (x : I → ℝ) : BddBelow (Set.range (fun y : S => V y + L*sumDist x y)) := by
  refine ⟨-B,?_⟩
  rintro _ ⟨y,rfl⟩
  exact le_add_of_le_of_nonneg (abs_le.mp (v _ y.property)).1
    (mul_nonneg h.pos (sumDist_pos ..))

omit [DecidableEq I] in
theorem agrees : EqOn (extend S V B L) V S := by
  intro x hx
  let y : S := ⟨x,hx⟩
  let : Nonempty S := ⟨y⟩
  apply le_antisymm
  · apply (min_le_right _ _).trans
    apply ciInf_le_of_le (h.below v x) y
    simp [y,sumDist_self]
  · exact le_min (abs_le.mp (v _ hx)).2 (le_ciInf (fun w => h.estimate x hx _ w.property))

include n

omit [DecidableEq I] in
theorem bounded (x : I → ℝ) : |extend S V B L x| ≤ B := by
  let := n.to_subtype
  have p := n.choose_spec
  have u : 0 ≤ B := (abs_nonneg _).trans (v _ p)
  refine abs_le.mpr ⟨le_min (by linarith) (le_ciInf fun y => ?_),min_le_left ..⟩
  exact le_add_of_le_of_nonneg (abs_le.mp (v _ y.property)).1
    (mul_nonneg h.pos (sumDist_pos ..))

omit [DecidableEq I] in
theorem variation : Variation Set.univ L (extend S V B L) := by
  let := n.to_subtype
  refine ⟨h.pos,?_⟩
  intro x _ y _
  unfold extend
  rw [← min_add_add_right]
  refine le_min (le_add_of_le_of_nonneg (min_le_left ..) (mul_nonneg h.pos (sumDist_pos ..))) ?_
  apply le_ciInf_add
  intro w
  apply (min_le_right _ _).trans
  apply ciInf_le_of_le (h.below v x) w
  linarith [mul_le_mul_of_nonneg_left (sumDist_add x y w) h.pos]

theorem potential : Potential L (extend S V B L) := by
  have j := h.variation n v
  refine ⟨h.pos,continuousOn_univ.mp j.lipschitz.continuousOn,
    ⟨-B,fun x => (abs_le.mp (h.bounded n v x)).1⟩,?_⟩
  intro x i t
  have u := j.estimate (x + Pi.single i t) (mem_univ _) x (mem_univ _)
  rw [sumDist_step] at u
  exact sub_le_iff_le_add'.mpr u

end Variation

end KSVacuum.Perturbed
