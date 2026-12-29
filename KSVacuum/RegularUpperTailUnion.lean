import KSVacuum.RegularUpperTailFace
import KSVacuum.RegularUpperTailSum

/-!
# Exponential probability of a loss anywhere in the spacetime history
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

variable {δ κ P V₀ : ℝ} {D₀ : ℕ → ℝ}

namespace GridRun
variable (t : GridRun X Y c B β n)
  {ν : Measure (t.level 0).Links} [IsFiniteMeasure ν]
  {D : Set (t.level 0).Links}

variable (s : t.Spacings z) (p : 0 < z 0)
include s p

theorem history_loss (hρ : 0 < ρ) (k : 0 < κ) (q : z n ≤ 1)
    (e : t.FaceBound z ρ κ ν) :
    ν.real (t.passes z ρ n le_rfl)ᶜ ≤
      faceLossPrice (κ/2) * (t.level n).sites * Scales.tail (κ/2) (z n) := by
  have f := t.rejected s p hρ (le_refl n) (D := Set.univ) (ν := ν)
    (D₀ := fun j => Scales.tail κ (z j))
    (fun j b a => by rw [Set.univ_inter]; exact e j b a)
  rw [Set.univ_inter] at f
  exact f.trans (t.face_sum_exp s p le_rfl k q)

theorem history_small (hρ : 0 < ρ) (k : 0 < κ) (e : t.FaceBound z ρ κ ν)
    (vol : (t.level n).sites * z n ^ 3 ≤ V₀) :
    ν.real (t.passes z ρ n le_rfl)ᶜ ≤ faceLossPrice κ * V₀ * z n := by
  have f := t.rejected s p hρ (le_refl n) (D := Set.univ) (ν := ν)
    (D₀ := fun j => Scales.tail κ (z j))
    (fun j b a => by rw [Set.univ_inter]; exact e j b a)
  rw [Set.univ_inter] at f
  refine (f.trans (t.face_sum s p le_rfl k)).trans ?_
  exact (le_of_eq (by ring : faceLossPrice κ * (t.level n).sites * z n ^ 4 =
    faceLossPrice κ * ((t.level n).sites * z n ^ 3) * z n)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vol (faceLossPrice_pos k).le)
        (t.positive s p le_rfl).le)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
