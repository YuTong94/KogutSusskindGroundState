import KSVacuum.CoverKernelRunPlan

/-!
# The exact two-layer cell of each weak Gaussian reduction
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

/-- Counts for one blocking step. The spatial quotient can have a
remainder. The grouping into pairs in time is exact. -/
structure FreeStep where
  parent : ℕ
  child : ℕ
  pitch : ℕ
  cells : ℕ
  pos : 0 < parent
  large : 100 ≤ pitch
  period : 0 < cells
  ratio : child / parent = pitch

namespace FreeStep
variable (s : FreeStep)

def parentClock (k : ℕ) := k*(2*s.cells)
def childClock (k : ℕ) := s.parentClock k * s.pitch
def size := 4 * (s.pitch * s.child^2 - s.parent^2)
def jac := (s.pitch:ℝ)^(24*s.parent^2)

theorem pitch_pos : 0 < s.pitch := lt_of_lt_of_le (by decide) s.large

theorem lower : s.pitch*s.parent ≤ s.child := by
  rw [← s.ratio]
  exact Nat.div_mul_le_self _ _

theorem upper : s.child < (s.pitch+1)*s.parent := by
  rw [← s.ratio]
  exact (Nat.div_lt_iff_lt_mul s.pos).mp (Nat.lt_succ_self _)

theorem child_ge : s.parent ≤ s.child :=
  (Nat.le_mul_of_pos_left _ s.pitch_pos).trans s.lower

theorem child_pos : 0 < s.child := s.pos.trans_le s.child_ge

theorem count_le : s.parent^2 ≤ s.pitch*s.child^2 :=
  (Nat.pow_le_pow_left s.child_ge 2).trans (Nat.le_mul_of_pos_left _ s.pitch_pos)

theorem jac_pos : 0 < s.jac :=
  pow_pos (Nat.cast_pos.mpr s.pitch_pos) _

/-- Three colours and two independent link variables per spacetime site
give six real coordinates on the quotient. -/
theorem dimension (k : ℕ) :
    3 * (k*s.cells) * s.size + 6 * s.parentClock k * s.parent^2 =
      6 * s.childClock k * s.child^2 := by
  rw [size,childClock,parentClock]
  have e := Nat.sub_add_cancel s.count_le
  calc
    _ = 12 * (k*s.cells) * (s.pitch * s.child^2 - s.parent^2 + s.parent^2) := by ring
    _ = _ := by rw [e]; ring

theorem jac_total (k : ℕ) :
    s.jac^(k*s.cells) = (s.pitch:ℝ)^(12*s.parentClock k*s.parent^2) := by
  rw [jac,parentClock,← pow_mul]
  congr 1
  ring

end FreeStep

variable {N q l m n j i : ℕ} (a : RunPlan N q l m n j)

include a in
theorem half_clock : 2 * (l/2) = l := Nat.mul_div_cancel' a.temporal

include a in
theorem half_pos : 0 < l/2 := by
  have := a.half_clock
  have := a.l_pos
  omega

/-- Read the plan in reverse. At i = j the child lattice has N sites
per side and the first pitch n need not divide N. -/
def freeStep (i : ℕ) (_h : i ≤ j) : FreeStep where
  parent := q*m^i
  child := if i = j then N else q*m^(i+1)
  pitch := if i = j then n else m
  cells := (l/2)*m^i
  pos := a.spatial_pos _
  large := by split <;> first | exact a.large.trans a.lower | exact a.large
  period := Nat.mul_pos a.half_pos (pow_pos a.m_pos i)
  ratio := by
    split
    · subst i; exact a.pitch
    · rw [pow_succ,← mul_assoc,Nat.mul_div_cancel_left _ (a.spatial_pos i)]

include a in
theorem pitch_le (h : i ≤ j) : (a.freeStep i h).pitch ≤ m^2 := by
  change (if i = j then n else m) ≤ m^2
  split
  · exact a.upper
  · exact a.lower.trans a.upper

theorem step_clock (h : i ≤ j) (k : ℕ) :
    (a.freeStep i h).parentClock k = k*l*m^i := by
  change k * (2 * (l/2*m^i)) = _
  rw [← mul_assoc (2:ℕ),a.half_clock,mul_assoc]

theorem first_clock (k : ℕ) : (a.freeStep j le_rfl).childClock k = k*l*n*m^j := by
  rw [FreeStep.childClock,step_clock]
  simp only [freeStep,↓reduceIte]
  ring

theorem adjacent_clock (h : i < j) (k : ℕ) :
    (a.freeStep i h.le).childClock k = (a.freeStep (i+1) h).parentClock k := by
  rw [FreeStep.childClock,step_clock,step_clock,pow_succ,← mul_assoc]
  simp only [freeStep,ite_eq_right h.ne]

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
