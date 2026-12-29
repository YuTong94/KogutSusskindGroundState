import KSVacuum.CoarseFrameCube
import KSVacuum.CoarseFrameRoom
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A uniform pointwise lower bound by avoiding cancellations in four real dimensions
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open TreeChart
variable {D : ℕ} {ε L : ℝ}

theorem compare_choices (f q q' : ℍ) (g : GroupQ) :
    ‖q-q'‖ ≤ ‖f + q * reprQ g‖ + ‖f + q' * reprQ g‖ := by
  have h := norm_sub_le (f + q * reprQ g) (f + q' * reprQ g)
  rwa [add_sub_add_left_eq_sub,← sub_mul,norm_mul,repr_unit,mul_one] at h

/-- There are more trial quaternions than possible subboxes for their bad
vertices. Two failures in one subbox would contradict separation of the
trials. This replaces the edge, face and cell extension by a local
perturbation before radial projection onto the unit three-sphere. -/
theorem Packing.avoid (P : Packing ε L) (h : 0 < D) (u : 0 ≤ L)
    (F : Offset → ℍ) (T : Offset → GroupQ)
    (v : ∀ q : ℍ, ‖q‖ ≤ ε → Variation D (L/D) (fun z => ‖F z + q * reprQ (T z)‖)) :
    ∃ q : ℍ, ‖q‖ ≤ ε ∧ ∀ z, InBox z D → P.d ≤ ‖F z + q * reprQ (T z)‖ := by
  let g := perturbation (m := P.m) P.t
  have a (i) : ‖g i‖ ≤ ε := (perturbation_size P.step i).trans P.small
  by_contra! bad
  choose y b e using fun i => bad (g i) (a i)
  obtain ⟨i,j,z,t⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => boxLabel h P.p (y i) (b i)) P.count
  have c := (v _ (a i)).bins h P.bins u (b i) (b j) t
  have d := (compare_choices (F (y j)) (g i) (g j) (T (y j))).trans
    (show _ ≤ P.d + 3*L/P.p + P.d from by
      linarith only [e i,e j,(abs_le.mp c).1])
  exact P.room.not_ge ((perturbation_apart P.step z).trans
    (mul_le_mul_of_nonneg_left d scale₄_pos.le))

end KSVacuum.Haar.Forest.Rect.CoarseFrame
