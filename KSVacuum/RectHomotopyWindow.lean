import KSVacuum.VarianceSymmetrySeries
import KSVacuum.VarianceSymmetryAligned
import KSVacuum.RectHomotopyChange
import KSVacuum.RectHomotopyQuadratic

/-!
# The lost quadratic entries use at least one endpoint outside the window
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l L : ℕ} (v : Energy.Lattice) (V : Edge n m l → GroupQ) (a : Fin 3) (e : Index)
  {d : ℕ} {g f : Uneven.AxisMap d} {c γ J K : ℝ} {D : Responses g f c}
  (cells : Assignment D γ J K) (p : 0 < γ)

def angleCap := Rect.logCost*2

theorem angleCap_pos : 0 < angleCap := mul_pos logCost_pos (by norm_num)

theorem datum_cap : ‖datum v V a e‖ ≤ angleCap := by
  rw [datum,Complex.norm_real]
  refine (norm_le_pi_norm _ _).trans ?_
  have b (x : GroupQ) : ‖angle x‖ ≤ angleCap := by
    have h := angle_bound x 1
    rw [inv_one,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (dist_max x 1) logCost_pos.le)
  exact b _

theorem box_lifted :
    lifted (imaginary (boxAngles n m l v L V)) a e =
      (boxAngles n m l v L V (linkAt n m l e) a : ℂ) := by
  simp only [lifted,imaginary,colour_embed,linkAt]

variable [NeZero n] [NeZero m] [NeZero l] (fit : FitsWindow n m l L)
include fit

theorem box_cap : ‖lifted (imaginary (boxAngles n m l v L V)) a e‖ ≤ angleCap := by
  rw [box_lifted,Complex.norm_real]
  refine (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans ?_)
  rw [windowLinks_angles v V fit]
  exact increment_norm (by norm_num : (0:ℝ) ≤ 2) (fun _ => dist_max _ _)

omit [NeZero n] [NeZero m] [NeZero l] in
theorem box_coincides (he : Series.distance v e ≤ L) :
    lifted (imaginary (boxAngles n m l v L V)) a e = datum v V a e := by
  rw [box_lifted,boxAngles_link v L V (by have := fit.1; omega)
    (by have := fit.2.1; omega) (by have := fit.2.2; omega) e he]
  rfl

include p

theorem box_lifted_gap :
    ‖lifted (imaginary (boxAngles n m l v L V)) a e - datum v V a e‖ ≤
      2 * angleCap * exp (-γ * L) * exp (γ * rootDist v e) := by
  have b := angleCap_pos
  by_cases he : Series.distance v e ≤ L
  · rw [box_coincides v V a e fit he,sub_self,norm_zero]
    positivity
  have r : (L:ℝ) ≤ rootDist v e := by
    have t : (L:ℝ) + 1 ≤ Series.distance v e := by exact_mod_cast Nat.lt_of_not_ge he
    linarith only [t,distance_le v e]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (box_cap v V a e fit) (datum_cap v V a e)).trans
  rw [← two_mul,mul_assoc (2*angleCap),← exp_add]
  apply le_mul_of_one_le_right (by positivity)
  exact one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left r p.le])

def quadraticCost (J : ℝ) := 3 * (2*angleCap*(2*angleCap)*J)

include cells in
theorem window_quadratic (x : Vert n m l) :
    |childQuadratic D (imaginary (boxAngles n m l (root x) L V)) x -
      rootQuadratic D (root x) V| ≤ quadraticCost J * exp (-γ*L) := by
  rw [childQuadratic,rootQuadratic,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b := angleCap_pos
  have h (i : Fin 3) := cover_cell_change b.le (box_cap (root x) V i · fit)
    (datum_cap (root x) V i) p (by positivity : 0 ≤ 2 * angleCap * exp (-γ * L))
    (box_lifted_gap (root x) V i · p fit) cells
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,quadraticCost]
  push_cast
  ring

end KSVacuum.Haar.Forest.Rect.Mesh
