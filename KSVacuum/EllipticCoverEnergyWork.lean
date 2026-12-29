import KSVacuum.EllipticCoverEnergyField

/-!
# Discrete Green identity for both temporal and spatial components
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

def work (X Y : VectorField G 2) := ∑ i, ⟪X i,Y i⟫_ℂ

def action (e : Frame G) (k : ℕ) (c : ℝ) (X : VectorField G 2) :=
  (work X (operator e k c X)).re / 2

omit [AddCommGroup G] in
theorem work_sub (X Y Z : VectorField G 2) : work (X-Y) Z = work X Z - work Y Z := by
  simp only [work,Pi.sub_apply,inner_sub_left,sum_sub_distrib]

omit [AddCommGroup G] in
theorem work_sub_right (X Y Z : VectorField G 2) : work Z (X-Y) = work Z X - work Z Y := by
  simp only [work,Pi.sub_apply,inner_sub_right,sum_sub_distrib]

omit [AddCommGroup G] in
theorem work_add (X Y Z : VectorField G 2) : work (X+Y) Z = work X Z + work Y Z := by
  simp only [work,Pi.add_apply,inner_add_left,sum_add_distrib]

omit [AddCommGroup G] in
theorem work_add_right (X Y Z : VectorField G 2) : work Z (X+Y) = work Z X + work Z Y := by
  simp only [work,Pi.add_apply,inner_add_right,sum_add_distrib]

theorem green (e : Frame G) (k : ℕ) (c : ℝ) (X Y : VectorField G 2) :
    work X (operator e k c Y) = (c:ℂ)⁻¹ *
      (⟪electricX e k X,electricX e k Y⟫_ℂ + ⟪electricY e k X,electricY e k Y⟫_ℂ +
        ⟪magnetic e k X,panel e k c (magnetic e k Y)⟫_ℂ) := by
  rw [work,operator,Fin.sum_univ_three]
  simp only [Pi.smul_apply,inner_smul_right]
  rw [show numerator e k c Y 2 =
    -(grad k (-e.x) (electricX e k Y) + grad k (-e.y) (electricY e k Y)) from rfl]
  simp only [numerator,Matrix.cons_val_zero,Matrix.cons_val_one,
    inner_add_right,inner_sub_right,inner_neg_right]
  rw [show electricX e k X = move e.time (X 0) - X 0 - grad k e.x (X 2) from rfl,
      show electricY e k X = move e.time (X 1) - X 1 - grad k e.y (X 2) from rfl,
      show magnetic e k X = grad k e.x (X 1) - grad k e.y (X 0) from rfl]
  simp only [inner_sub_left,move_left,grad_left]
  ring

theorem symmetric (e : Frame G) (k : ℕ) (hc : 0 < c) (X Y : VectorField G 2) :
    conj (work X (operator e k c Y)) = work Y (operator e k c X) := by
  rw [green,green,map_mul,map_inv₀,Complex.conj_ofReal,map_add,map_add,
    inner_conj_symm,inner_conj_symm,inner_conj_symm,panel_left e k hc]

theorem diagonal (e : Frame G) (k : ℕ) (c : ℝ) (X : VectorField G 2) :
    (work X (operator e k c X)).re = c⁻¹ *
      (‖electricX e k X‖^2 + ‖electricY e k X‖^2 +
        (⟪magnetic e k X,panel e k c (magnetic e k X)⟫_ℂ).re) := by
  rw [green,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.add_re,Complex.add_re]
  simp only [← RCLike.re_to_complex,inner_self_eq_norm_sq]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
