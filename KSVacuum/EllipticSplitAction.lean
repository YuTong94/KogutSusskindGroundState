import KSVacuum.EllipticSplitPortion

/-!
# Exact dynamic programming lower bound with freely chosen internal traces
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {p : ℕ} {Z : Finset (Site N)}

namespace SplitTime
variable (w : Level k r (p:ℝ)⁻¹)

namespace Pieces
variable (A : Pieces r c N)

def work (k p : ℕ) (Q U : Slice N) (j : ℕ) :=
  Segment.boundary k r c (time p j) Q U (A.plane j) (A.shift Q j)

theorem work_zero (h : A.Joins p Q U) (k : ℕ) : A.work k p Q U 0 = 0 := by
  rw [work,zero,start,Segment.boundary]
  apply test_zero
  rw [map_zero,add_zero,path_zero]
  exact h.first

include w in
theorem work_last (h : A.Joins p Q U) : A.work k p Q U p = 0 := by
  rw [work,last w,h.shift_zero A,Segment.boundary]
  apply test_zero
  rw [map_zero,add_zero,path_one]
  exact h.last

theorem one_piece (hc : 0 < c) (Q U : Slice N) (j : ℕ) :
    (A.path j).value =
      (part w c Q U j).excess (A.path j) (A.shift Q j) + (part w c Q U j).portion univ +
      (p:ℝ)⁻¹*c⁻¹*(A.work k p Q U (j+1) - A.work k p Q U j) := by
  rw [(part w c Q U j).decomposition (A.path j) (A.shift Q j) hc,work,work,next,move]
  rfl

theorem decomposition (hc : 0 < c) (h : A.Joins p Q U) :
    A.value p = (∑ j ∈ range p, (part w c Q U j).excess (A.path j) (A.shift Q j)) +
      (p:ℝ)⁻¹ * cellEnergy k c univ Q U := by
  rw [value]
  simp only [A.one_piece w hc Q U,sum_add_distrib,← Finset.mul_sum,sum_range_sub,
    A.work_zero h k,A.work_last w h,sub_zero,mul_zero,add_zero,sum_portions]

include w in
theorem lower (hc : 0 < c) (h : A.Joins p Q U) :
    (p:ℝ)⁻¹ * cellEnergy k c univ Q U ≤ A.value p := by
  rw [A.decomposition w hc h]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => Segment.nonneg _ _ _ hc)

theorem zero_excess (hc : 0 < c) (h : A.Joins p Q U)
    (he : A.value p = (p:ℝ)⁻¹ * cellEnergy k c univ Q U) {j : ℕ} (hj : j < p) :
    (part w c Q U j).excess (A.path j) (A.shift Q j) = 0 := by
  rw [A.decomposition w hc h,add_eq_right] at he
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Segment.nonneg _ _ _ hc)).mp he j (mem_range.mpr hj)

include w in
theorem local_minimum (hc : 0 < c) (h : A.Joins p Q U)
    (he : A.value p = (p:ℝ)⁻¹ * cellEnergy k c univ Q U) (Z : Finset (Site N)) :
    A.localValue p Z = (p:ℝ)⁻¹ * cellEnergy k c Z Q U := by
  rw [← sum_portions w,localValue]
  exact sum_congr rfl fun j hj => Segment.local_eq _ _ _ hc
    (A.zero_excess w hc h he (mem_range.mp hj)) Z

end Pieces

end SplitTime

end KSVacuum.Uneven.Slab.Elliptic
