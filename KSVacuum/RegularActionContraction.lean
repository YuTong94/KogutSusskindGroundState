import KSVacuum.RegularActionProfile
import KSVacuum.RegularActionPositive

/-!
# Contraction of the frame discrepancy against the localized positive matrix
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

theorem reserve_bound {F : Index → ℂ} (p : 0 < γ) (s : Assignment D γ J K)
    (b : BoundedData F) (u : 0 ≤ C) (w : ∀ e, ‖F e‖^2 ≤ C * exp (γ*rootDist y e)) :
    D.value y F ≤ C * J := by
  let M := D.matrix y
  have h := s.weight y
  have z := (h.summable y p b b).norm
  have r : ∀ i, ‖Energy.Flow.term M F F i‖ ≤ C * weightedEntries y γ M i := by
    rintro ⟨e,j⟩
    rw [Energy.Flow.term,norm_mul,norm_mul,RCLike.norm_conj,weightedEntries,
      ← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    let L := max (rootDist y e) (rootDist y j)
    have t (i : Index) (d : rootDist y i ≤ L) : ‖F i‖^2 ≤ C * exp (γ*L) :=
      (w i).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left d p.le)) u)
    change ‖F e‖*‖F j‖ ≤ C * exp (γ*L)
    nlinarith only [sq_nonneg (‖F e‖-‖F j‖),t e (le_max_left ..),t j (le_max_right ..)]
  have q := (norm_tsum_le_tsum_norm z).trans (z.tsum_le_tsum r (h.1.mul_left C))
  rw [tsum_mul_left] at q
  exact (Complex.re_le_norm _).trans (q.trans (mul_le_mul_of_nonneg_left h.2 u))

variable [NeZero N] [NeZero M] [NeZero T]
variable (s : Assignment D γ J K) (p : 0 < γ) (q : Curvature U δ)
  (m : InBox (displace v y) 7)
include s p q m

theorem contracted :
    D.value y (discrepancy U v y a) ≤ reserve U v γ δ * J :=
  reserve_bound y p s (discrepancy_bounded ..) (reserve_nonneg ..)
    (fun i => error_square U v y i a p q m)

theorem cell_comparison :
    ∑ a, D.value y (datum v U a) ≤
      2 * ∑ a, D.value y (datum y U a) + 6 * (reserve U v γ δ * J) := by
  have w (a : Fin 3) : D.value y (datum v U a) ≤
      2 * D.value y (datum y (rotated U v y) a) + 2 * (reserve U v γ δ * J) :=
    (reduced U v y a s p).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (contracted U v y a s p q m) zero_le_two))
  refine (sum_le_sum (s := univ) (fun a _ => w a)).trans_eq ?_
  rw [sum_add_distrib,← Finset.mul_sum,rotated_sum U v y s p,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
