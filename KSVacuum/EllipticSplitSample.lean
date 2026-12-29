import KSVacuum.EllipticSplitAction

/-!
# Parent traces at the child planes for arbitrary temporal allocations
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

def fill (X : Fields N) (u : Nodes N) : Slice N where
  field := (field N).symm fun i => if i = 2 then node N u else field N X i
  force := 0

omit [NeZero N] in
theorem fill_time (X : Fields N) (u : Nodes N) : component 2 N (fill X u).field = u := by
  rfl

omit [NeZero N] in
theorem fill_space (X : Fields N) (u : Nodes N) (hi : i ≠ 2) :
    component i N (fill X u).field = component i N X := by
  change (node N).symm (if i = 2 then node N u else field N X i) = _
  rw [ite_eq_right hi]
  rfl

omit [NeZero N] in
theorem fill_zero (X : Fields N) (u : Nodes N) : Vanishes (X - (fill X u).field) := by
  simp only [Vanishes,map_sub,fill_space X u (by decide : (0:Fin 3) ≠ 2),
    fill_space X u (by decide : (1:Fin 3) ≠ 2),sub_self,and_self]

variable (c : ℝ) (Q U : Slice N) (b : ℕ → Nodes N)

def offset (j : ℕ) := ∑ i ∈ range j, (component 2 N Q.field - b i)

def sample (j : ℕ) :=
  fill ((part w c Q U j).X 0 - G r 0 N (offset Q b j)) (b j)

theorem sample_time (j : ℕ) : component 2 N (sample w c Q U b j).field = b j :=
  fill_time _ _

theorem offset_succ (j : ℕ) :
    offset Q b (j+1) = offset Q b j + Segment.step Q (sample w c Q U b j) := by
  rw [Segment.step,sample_time,offset,sum_range_succ]
  rfl

theorem sample_left (j : ℕ) :
    Vanishes ((part w c Q U j).fieldAt (sample w c Q U b j) (offset Q b j) 0 -
      (sample w c Q U b j).field) := by
  rw [Segment.fieldAt,zero_smul,add_zero]
  exact fill_zero _ _

theorem sample_right (j : ℕ) :
    Vanishes ((part w c Q U j).fieldAt (sample w c Q U b j) (offset Q b j) 1 -
      (sample w c Q U b (j+1)).field) := by
  rw [Segment.fieldAt,one_smul,← offset_succ]
  have a : (part w c Q U j).X 1 = (part w c Q U (j+1)).X 0 := by
    rw [Segment.X,Segment.X,Segment.time_one,Segment.time_zero,part,part,next]
  rw [a]
  exact fill_zero _ _

def recover : Pieces r c N where
  plane := sample w c Q U b
  path j := (part w c Q U j).recover _ (offset Q b j)
    (sample_left w c Q U b j) (sample_right w c Q U b j)

theorem recover_value :
    (recover w c Q U b).value p = (p:ℝ)⁻¹ * cellEnergy k c univ Q U := by
  simp only [Pieces.value,recover,Segment.recover_value,sum_portions]

end SplitTime

end KSVacuum.Uneven.Slab.Elliptic
