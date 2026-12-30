import KSVacuum.WeakMaxwellConvex
import KSVacuum.WeakMaxwellCharges

/-!
# Averaging periodic competitors preserves the energy upper bound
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

variable [NeZero N] [NeZero M] [NeZero T] {I : Type} [Fintype I] [Nonempty I]

theorem average_bound (s : Valid D N M) (A : I → Edge N M T → ℍ) {E : ℝ}
    (u : ∀ i, leading D (A i) ≤ E) : leading D (avg A) ≤ E := by
  obtain ⟨γ,J,K,a,p⟩ := s.1
  let w := (Fintype.card I : ℝ)⁻¹
  have q : 0 ≤ w := by unfold w; positivity
  have r : ∑ _ : I, w = 1 := by
    have b : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [w,b]
  have t := (leading_convex (T := T) a p).map_sum_le (t := univ)
    (w := fun _ : I => w) (p := A) (fun _ _ => q) r (fun _ _ => Set.mem_univ _)
  rw [avg,Finset.smul_sum]
  refine t.trans ?_
  simp only [smul_eq_mul]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (u i) q).trans_eq
    (by rw [← sum_mul,r,one_mul])

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
