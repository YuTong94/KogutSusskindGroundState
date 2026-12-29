import KSVacuum.RegularActionBox
import KSVacuum.RectTensorComponents

/-!
# Uniformly bounded exact gradient and nonlinear remainder
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y b : Energy.Lattice) (e : Index) (i a : Fin 3)
variable {r R : ℕ} {δ C : ℝ}
variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K : ℝ} {D : Responses g f c}

def gauge (b : Energy.Lattice) : ℂ := angle (transport U v y b) a

def aligned := datum v U a - gradient (gauge U v y a)

def discrepancy := aligned U v y a - datum y (rotated U v y) a

theorem gauge_bound : ‖gauge U v y a b‖ ≤ logCost*2 := by
  rw [gauge,Complex.norm_real]
  refine (norm_le_pi_norm _ _).trans ?_
  have h := angle_bound (transport U v y b) 1
  rw [inv_one,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (dist_max _ _) logCost_pos.le)

theorem gauge_growth : PolynomialGrowth (gauge U v y a) := by
  have := logCost_pos
  exact ⟨0,logCost*2,by positivity,fun b => by
    rw [pow_zero,mul_one]; exact gauge_bound U v y b a⟩

theorem gauge_bounded : BoundedData (gradient (gauge U v y a)) := by
  have := logCost_pos
  exact ⟨logCost*2+logCost*2,by positivity,fun i => (norm_sub_le ..).trans
    (add_le_add (gauge_bound U v y _ a) (gauge_bound U v y _ a))⟩

theorem bounded_sub {F G : Index → ℂ} (p : BoundedData F) (q : BoundedData G) :
    BoundedData (F-G) := by
  obtain ⟨A,j,b⟩ := p
  obtain ⟨B,k,d⟩ := q
  exact ⟨A+B,add_nonneg j k,fun i => (norm_sub_le ..).trans (add_le_add (b i) (d i))⟩

theorem aligned_bounded : BoundedData (aligned U v y a) :=
  bounded_sub (Series.datum_bounded ..) (gauge_bounded ..)

theorem discrepancy_bounded : BoundedData (discrepancy U v y a) :=
  bounded_sub (aligned_bounded ..) (Series.datum_bounded ..)

theorem aligned_eq (s : Assignment D γ J K) (p : 0 < γ) :
    D.value y (aligned U v y a) = D.value y (datum v U a) :=
  s.tree_value p (Series.datum_bounded ..) (gauge_growth ..) y

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
