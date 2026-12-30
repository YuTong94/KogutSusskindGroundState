import KSVacuum.WeakMaxwellStep

/-!
# The total periodic minimum gives a lower bound for each finite-order twist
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
variable {r : ℕ} {u v : Uneven.AxisMap r} {E : Responses u v c} {C : ℝ}
variable {P : Mesh k N M T n m l}
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
open Linearized
variable (s : PeriodicStep P D E C)
variable {q : ℕ} [NeZero q]
include s

theorem PeriodicStep.lower (A : Edge N M (T*q) → ℍ) (sk : Linearized.Skew A) :
    leading E (Linearized.read (cycleMesh P q) A) ≤ k * leading D A := by
  let Q := cycleMesh P q
  let Y := Linearized.read Q A
  have st : Linearized.Skew Y := by
    rw [show Y = read Q 1 A from (untwisted Q A).symm]
    exact read_skew Q 1 sk
  obtain ⟨Z,z,_⟩ := s.lift q Y st
  have r : Linearized.read Q A = imaginary (colourField Y) :=
    (imaginary_colourField _ st).symm
  calc
    _ = ∑ y, Mesh.childQuadratic E Y y := by
      simp only [← bill_one,← total_one,total]
      rfl
    _ = ∑ y, (k:ℝ) * Q.parentQuadratic D Z y :=
      sum_congr rfl fun y _ => (s.assign q Y Z st z y).symm
    _ = (k:ℝ) * leading D Z := by rw [← mul_sum,Q.parentQuadratic_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (z.2.2 A sk r) (Nat.cast_nonneg _)

theorem PeriodicStep.closed_lower {Ω : GroupQ} (h : Ω ^ q = 1) (A : Edge N M T → ℍ)
    (sk : Linearized.Skew A) :
    total E Ω (read P Ω A) ≤ k*total D Ω A := by
  have r := s.lower (inflate q Ω A) (inflate_skew sk)
  rw [read_inflate P h,periodic_parent P h s.parent (read_skew P Ω sk),
    periodic_total P h s.child sk,mul_left_comm (k:ℝ)] at r
  exact (mul_le_mul_iff_right₀ (cycled P q).degree_pos).mp r

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
