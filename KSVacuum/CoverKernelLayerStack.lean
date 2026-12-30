import KSVacuum.CoverKernelLayerVolume
import KSVacuum.FiberLedger

/-!
# A common Gaussian conversion on the actual short time circle
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

open Weak Oscillator CircleLog

variable {N q l m n j i : ℕ} {hm : 1 < m} {x z b c α B δ D : ℝ}
  (a : RunPlan N q l m n j)

include a in
theorem spacing_pos (hz : 0 < z) (u : ℕ) : 0 < spacing m n z u := by
  have := a.m_pos
  have := a.n_pos
  cases u <;> simp only [spacing] <;> positivity

/-- One real kernel per step, independent of the clock multiplier and
the colour twist. The index counts from the coarsest pair of time slices. -/
structure Blocks (α B δ D : ℝ) where
  H : ∀ i (hi : i ≤ j), Kernel (Fin (a.freeStep i hi).size)
  bound : ∀ i hi, Fiber α B δ D (complexKernel (H i hi))

variable {a}

namespace Blocks
variable (d : a.Blocks α B δ D)

def layer (hz : 0 < z) (i : ℕ) (hi : i ≤ j) : Layer α B δ D where
  size := (a.freeStep i hi).size
  H := d.H i hi
  control := d.bound i hi
  cells := (a.freeStep i hi).cells
  period := (a.freeStep i hi).period
  spacing := spacing m n z (j-i)
  pos := a.spacing_pos hz _
  jac := (a.freeStep i hi).jac
  det := (a.freeStep i hi).jac_pos

/-- Extend the finite list past its last index for the stack interface. -/
def layers (hz : 0 < z) (i : ℕ) := d.layer hz (min i j) (min_le_right _ _)

theorem layers_eq (hz : 0 < z) (hi : i ≤ j) :
    d.layers hz i = d.layer hz i hi := by
  unfold layers
  simp only [min_eq_left hi]

theorem periods (hz : 0 < z) (g : GridAt m hm N x b q) (hx : 0 < x) (h₁ : x ≤ 1)
    (r : R x^2 ≤ ((l/2:ℕ):ℝ)) :
    CircleLog.Periods (range (j+1)) (d.layers hz) (Fin 3) x (cellBudget m) := by
  constructor
  · intro i hi
    have e := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [d.layers_eq hz e]
    exact a.depth_le e r
  · intro i hi
    have e := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [d.layers_eq hz e,Layer.volume,Fintype.card_fin,Nat.cast_ofNat]
    exact a.cell_volume g e hx h₁ r

/-- A single conversion for both circle lengths, both insertion strengths
and every twist. The two scalar terms are given per short circle. -/
def conversion (g : GridAt m hm N x b q) (θ : Threshold) (hx : 0 < x) (h₁ : x ≤ 1)
    (hc : 0 < c) (hs : 2*c ≤ 1) (eq : l = θ.periods (c*b/x))
    (phys micro : ℝ) : Conversion α B δ D (cellBudget m) x where
  steps := range (j+1)
  data := d.layers (div_pos hx (Nat.cast_pos.mpr ((a.spatial_pos j).trans_le a.first_size)))
  periods := d.periods _ g hx h₁ (enough_cells g θ hx hc hs eq a.temporal)
  physical := phys
  microscopic := micro

end Blocks

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
