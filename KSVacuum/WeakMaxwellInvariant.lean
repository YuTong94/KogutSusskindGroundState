import KSVacuum.WeakMaxwellRoll

/-!
# Invariance of the untwisted energy under a translated colour frame
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c γ J K B β : ℝ} {D : Responses g f c}
variable {q : ℕ} (T : ℕ) (Ω : GroupQ) (j : ℤ) (A : Edge N M (T*q) → ℍ)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero q]
variable (s : Valid D N M) (sk : Linearized.Skew A)
include s sk

theorem roll_charge (v : Energy.Lattice) :
    charge D v (periodize (roll T Ω j A)) =
      charge D (v + periodMove T N M j) (periodize A) := by
  obtain ⟨γ,J,K,a,p⟩ := s.1
  let z := periodMove T N M j
  have b (i : Index) : ‖(periodize A ∘ Energy.offset z) i‖ ≤ ‖A‖ :=
    norm_le_pi_norm _ _
  have r (i : Index) : ((periodize A ∘ Energy.offset z) i).re = 0 := sk _
  rw [show periodize (roll T Ω j A) =
    (fun i => turn ((Ω^j)⁻¹) ((periodize A ∘ Energy.offset z) i)) from
      funext (roll_cover T Ω j A),charge_turn a p v b _ r]
  exact (charge_shift s T (j,0) v _).symm

theorem leading_roll : leading D (roll T Ω j A) = leading D A := by
  rw [← total_one,← total_one]
  let e := Equiv.addRight (project N M (T*q) (periodMove T N M j))
  refine Fintype.sum_equiv e _ _ fun x => ?_
  change bill D 1 (roll T Ω j A) x = bill D 1 A (x + _)
  rw [bill,unwind_first,roll_charge T Ω j A s sk,← unwind_first A,charge_project s 1 sk,
    projected_add,root_projects]
  rfl

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
