import KSVacuum.VarianceSymmetryParityRows

/-!
# Time translation and parity averaging preserve all coefficient bounds
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d n m l : ℕ} {F : Coefficient d} {G : Entries} {α C : ℝ}

theorem weight_offset (v u : Energy.Lattice) (I : Slots d) :
    weight α (v+u) (offsetSlots u d I) = weight α v I := by
  simp only [weight,reach,offsetSlots_apply,distance_offset]

theorem slide_controlled (h : Controlled F α C) (u : Energy.Lattice) :
    Controlled (slideEntry u F) α C := by
  apply controlled_of_finset
  intro v s
  have t := controlled_finset h (v+u) (s.image (offsetSlots u d))
  rw [sum_image (offsetSlots u d).injective.injOn] at t
  simpa only [weight_offset,slideEntry] using t

theorem parity_controlled (h : Controlled F α C) : Controlled (parityEntry F) α C := by
  apply controlled_of_finset
  intro v s
  calc
    _ ≤ ∑ I ∈ s, (weight α v I * |F v I| +
        weight α v I * |slideEntry reverseLayer F v I|) / 2 := by
      refine sum_le_sum fun I _ => ?_
      rw [parityEntry,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_add,← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_add_le _ _) (exp_pos _).le) (by norm_num)
    _ ≤ C := by
      rw [← sum_div,sum_add_distrib]
      linarith [controlled_finset h v s,controlled_finset (slide_controlled h reverseLayer) v s]

theorem slide_isotropic (h : Isotropic F) (u : Energy.Lattice) :
    Isotropic (slideEntry u F) :=
  fun v e X g => h (v+u) (fun i => Energy.offset u (e i)) X g

theorem parity_colour (F : Coefficient d) (v : Energy.Lattice) (e : Fin d → Index)
    (X : Fin d → Color) :
    colourSum (parityEntry F) v e X =
      (colourSum F v e X + colourSum (slideEntry reverseLayer F) v e X)/2 := by
  unfold colourSum
  rw [← sum_add_distrib,sum_div]
  exact sum_congr rfl fun _ _ => by rw [parityEntry,div_mul_eq_mul_div,add_mul]

theorem parity_isotropic (h : Isotropic F) : Isotropic (parityEntry F) := by
  intro v e X g
  rw [parity_colour,parity_colour,h,slide_isotropic h]

theorem BoundedEntries.parity (a : BoundedEntries G α C) :
    BoundedEntries (parityMean G) α C where
  admissible j d l b := parity_controlled (a.admissible j d l b)
  classical d hd := parity_isotropic (a.classical d hd)
  lower j hj d hd := parity_isotropic (a.lower j hj d hd)
  slots j d l b v q σ := by
    refine congrArg (· / 2) (congrArg₂ (· + ·) (a.slots j d l b v q σ) ?_)
    exact a.slots j d l b (v + reverseLayer) (offsetSlots reverseLayer d q) σ

end KSVacuum.Haar.Forest.Rect.Mesh
