import KSVacuum.WeakMaxwellColour
import KSVacuum.WeakMaxwellCircle

/-!
# Shift invariance of grouped cell energies on the twisted lift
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

/-- Physical estimates for one assigned response and its two spatial periods. -/
def Valid (D : Responses g f c) (N M : ℕ) : Prop :=
  (∃ γ J K, Assignment D γ J K ∧ 0 < γ) ∧
    ∃ X Y B β, g.Repeats N X ∧ f.Repeats M Y ∧ CompleteGrid g f c B β ∧ 0 < c

theorem charge_shift (s : Valid D N M) (t : ℕ) (d v : Energy.Lattice) (W : Index → ℍ) :
    charge D (v + Energy.stride t N M d) W =
      charge D v (W ∘ Energy.offset (Energy.stride t N M d)) := by
  obtain ⟨X,Y,B,β,e,a,b,p⟩ := s.2
  exact sum_congr rfl fun i _ => D.shift_value e a t d b p v (component W i)

variable [NeZero N] [NeZero M] [NeZero T]
variable (s : Valid D N M) (Ω : GroupQ) {A : Edge N M T → ℍ} (sk : Linearized.Skew A)

include s sk
theorem charge_period (d v : Energy.Lattice) :
    charge D (v + Energy.stride T N M d) (unfoldField Ω A) =
      charge D v (unfoldField Ω A) := by
  obtain ⟨γ,J,K,cells,p⟩ := s.1
  rw [charge_shift s]
  have e : unfoldField Ω A ∘ Energy.offset (Energy.stride T N M d) =
      fun i => turn (Ω ^ d.1) (unfoldField Ω A i) := funext (winding A Ω d)
  rw [e]
  exact charge_turn cells p v (unfold_norm Ω A) _ (by
    intro i
    rw [unfoldField,turn_re]
    exact sk _)

theorem charge_project (v : Energy.Lattice) :
    charge D v (unfoldField Ω A) = bill D Ω A (project N M T v) := by
  obtain ⟨d,r⟩ := chosen_root (N := N) (M := M) (T := T) v
  conv_lhs => rw [← r,charge_period s Ω sk]
  rfl

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
