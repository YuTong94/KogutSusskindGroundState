import KSVacuum.EllipticCoverEnergyWork

/-!
# The stationary action is least, and all minimizers have identical boundary circulations
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}
variable {X Y : VectorField G p}

def EqualFaces (e : Frame G) (k : ℕ) (X Y : VectorField G p) :=
  electricX e k X = electricX e k Y ∧ electricY e k X = electricY e k Y ∧
    magnetic e k X = magnetic e k Y

theorem action_nonneg (e : Frame G) (k : ℕ) (hc : 0 < c) (X : VectorField G 2) :
    0 ≤ action e k c X := by
  rw [action,diagonal]
  have := panel_nonneg e k hc (magnetic e k X)
  positivity

theorem vanishing (e : Frame G) (k : ℕ) (hc : 0 < c) (X : VectorField G 2)
    (z : action e k c X ≤ 0) :
    electricX e k X = 0 ∧ electricY e k X = 0 ∧ magnetic e k X = 0 := by
  rw [action,diagonal,div_le_iff₀ (by norm_num : (0:ℝ) < 2),zero_mul,
    ← mul_zero c⁻¹,mul_le_mul_iff_right₀ (by positivity : 0 < c⁻¹)] at z
  have p := panel_nonneg e k hc (magnetic e k X)
  have x := sq_nonneg ‖electricX e k X‖
  have y := sq_nonneg ‖electricY e k X‖
  exact ⟨norm_eq_zero.mp (by nlinarith),norm_eq_zero.mp (by nlinarith),
    panel_strict e k hc _ (by linarith)⟩

theorem add_action (e : Frame G) (k : ℕ) (hc : 0 < c) (X Y : VectorField G 2)
    (h : work (Y-X) (operator e k c X) = 0) :
    action e k c Y = action e k c X + action e k c (Y-X) := by
  have w := symmetric e k hc (Y-X) X
  rw [h,map_zero,operator_sub,work_sub_right] at w
  rw [work_sub] at h
  simp only [action,operator_sub,work_sub,work_sub_right,Complex.sub_re]
  rw [sub_eq_zero.mp h,sub_eq_zero.mp w.symm]
  ring

theorem minimum (e : Frame G) (k : ℕ) (hc : 0 < c) (X Y : VectorField G 2)
    (h : work (Y-X) (operator e k c X) = 0) :
    action e k c X ≤ action e k c Y ∧
    (action e k c Y ≤ action e k c X → EqualFaces e k Y X) := by
  rw [add_action e k hc X Y h]
  refine ⟨le_add_of_nonneg_right (action_nonneg e k hc _), fun z => ?_⟩
  have v := vanishing e k hc (Y-X) (by linarith)
  simpa only [x_sub,y_sub,magnetic_sub,sub_eq_zero,EqualFaces] using v

theorem unique (e : Frame G) (k : ℕ) (hc : 0 < c) (X Y : VectorField G 2)
    (h : work (Y-X) (operator e k c X) = 0) (h' : work (X-Y) (operator e k c Y) = 0) :
    EqualFaces e k Y X :=
  (minimum e k hc X Y h).2 (minimum e k hc Y X h').1

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
