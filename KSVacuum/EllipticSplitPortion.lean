import KSVacuum.EllipticSegmentRecovery

/-!
# Uniform time partitions and the sum of the exact local parent portions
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

def time (p j : ℕ) := (j:ℝ)*(p:ℝ)⁻¹

theorem zero (p : ℕ) : time p 0 = 0 := by simp [time]

theorem next (p j : ℕ) : time p (j+1) = time p j + (p:ℝ)⁻¹ := by
  simp [time,add_mul]

include w in
theorem count : 0 < p := by
  have a := inv_pos.mp w.radius
  exact_mod_cast a

include w in
theorem last : time p p = 1 :=
  mul_inv_cancel₀ (by exact_mod_cast (count w).ne')

def part (c : ℝ) (Q U : Slice N) (j : ℕ) : Segment k r c Q U :=
  ⟨time p j,(p:ℝ)⁻¹,w⟩

theorem sum_portions (c : ℝ) (Q U : Slice N) (Z : Finset (Site N)) :
    ∑ j ∈ range p, (part w c Q U j).portion Z = (p:ℝ)⁻¹ * cellEnergy k c Z Q U := by
  have b := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (a := time p) (n := p) (fun _ _ => (cellPower_continuous k c Z Q U).intervalIntegrable _ _)
  rw [zero,last w] at b
  simp only [Segment.portion_eq,part,← next,← Finset.mul_sum,b,cellEnergy]

structure Pieces (r : ℕ) (c : ℝ) (N : ℕ) [NeZero N] where
  plane : ℕ → Slice N
  path : ∀ j, Trial r c (plane j) (plane (j+1))

namespace Pieces
variable (A : Pieces r c N)

def value (p : ℕ) := ∑ j ∈ range p, (A.path j).value

def localValue (p : ℕ) (Z : Finset (Site N)) := ∑ j ∈ range p, (A.path j).localValue Z

def shift (Q : Slice N) (j : ℕ) := ∑ i ∈ range j, Segment.step Q (A.plane i)

theorem start (Q : Slice N) : A.shift Q 0 = 0 := by simp [shift]

theorem move (Q : Slice N) (j : ℕ) :
    A.shift Q (j+1) = A.shift Q j + Segment.step Q (A.plane j) :=
  sum_range_succ _ _

structure Joins (p : ℕ) (Q U : Slice N) : Prop where
  first : Vanishes ((A.plane 0).field - Q.field)
  last : Vanishes ((A.plane p).field - U.field)
  total : ∑ j ∈ range p, component 2 N (A.plane j).field =
    p • component 2 N Q.field

theorem Joins.shift_zero (h : A.Joins p Q U) : A.shift Q p = 0 := by
  rw [shift]
  simp only [Segment.step,sum_sub_distrib,sum_const,card_range,h.total,sub_self]

end Pieces

end SplitTime

end KSVacuum.Uneven.Slab.Elliptic
