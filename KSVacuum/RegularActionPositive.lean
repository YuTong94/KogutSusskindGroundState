import KSVacuum.RegularActionRemainder
import KSVacuum.RectGaugePair

/-!
# Comparing the positive cell forms after changing the tree frame
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y b : Energy.Lattice) (e : Index) (i a : Fin 3)
variable {r R : ℕ} {δ C : ℝ}
variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K : ℝ} {D : Responses g f c}
variable (s : Assignment D γ J K) (p : 0 < γ)
include s p

theorem two_values {F G : Index → ℂ} (u : BoundedData F) (w : BoundedData G) :
    D.value y F ≤ 2*D.value y G + 2*D.value y (F-G) := by
  have t := bounded_sub u w
  have b := bounded_sub w t
  have r := s.weight y
  have q : pairing (D.matrix y) F F + pairing (D.matrix y) (G-(F-G)) (G-(F-G)) =
      2 * pairing (D.matrix y) G G + 2 * pairing (D.matrix y) (F-G) (F-G) := by
    unfold pairing
    rw [← (r.summable y p u u).tsum_add (r.summable y p b b),← tsum_mul_left,← tsum_mul_left,
      ← ((r.summable y p w w).mul_left 2).tsum_add ((r.summable y p t t).mul_left 2)]
    exact tsum_congr fun z => by simp only [Energy.Flow.term,Pi.sub_apply,map_sub]; ring
  have e := congrArg Complex.re q
  simp only [two_mul,Complex.add_re] at e
  have h := s.positive y _ b
  unfold Responses.value at h ⊢
  linarith only [e,h]

theorem reduced :
    D.value y (datum v U a) ≤ 2*D.value y (datum y (rotated U v y) a) +
      2*D.value y (discrepancy U v y a) := by
  rw [← aligned_eq U v y a s p]
  exact two_values y s p (aligned_bounded ..) (Series.datum_bounded ..)

theorem rotated_sum :
    ∑ a, D.value y (datum y (rotated U v y) a) = ∑ a, D.value y (datum y U a) := by
  rw [← Series.tensor_evaluates y s p,← Series.tensor_evaluates y s p]
  exact Mesh.evaluate_frame (Series.tensor_bound s p) p y U _ (Mesh.tensor_isotropic D)

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
