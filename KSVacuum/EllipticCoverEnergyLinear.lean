import KSVacuum.EllipticCoverEnergyShift

/-!
# Complex linearity of the elastic operator and its right pairing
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

theorem grad_smul (k : ℕ) (x : G) (a : ℂ) (u : Signal G p) :
    grad k x (a • u) = a • grad k x u := by
  rw [grad,grad,map_smul,← smul_sub,smul_comm]

theorem panel_smul (e : Frame G) (k : ℕ) (c : ℝ) (a : ℂ) (u : Signal G p) :
    panel e k c (a • u) = a • panel e k c u := by
  rw [panel,panel,sides,sides,map_smul,map_smul,map_smul,← smul_add,map_smul,
    smul_comm (2:ℂ) a,smul_add a]

theorem operator_smul (e : Frame G) (k : ℕ) (c : ℝ) (a : ℂ) (X : VectorField G p) :
    operator e k c (a • X) = a • operator e k c X := by
  rw [operator,operator,smul_comm a]
  congr 1
  have t : electricX e k (a • X) = a • electricX e k X := by
    simp only [electricX,Pi.smul_apply,map_smul,grad_smul,smul_sub]
  have b : electricY e k (a • X) = a • electricY e k X := by
    simp only [electricY,Pi.smul_apply,map_smul,grad_smul,smul_sub]
  have r : magnetic e k (a • X) = a • magnetic e k X := by
    simp only [magnetic,Pi.smul_apply,grad_smul,smul_sub]
  funext i
  fin_cases i <;> simp [numerator,t,b,r,panel_smul,grad_smul,smul_sub,smul_add]

theorem operator_add (e : Frame G) (k : ℕ) (c : ℝ) (X Y : VectorField G p) :
    operator e k c (X+Y) = operator e k c X + operator e k c Y := by
  have t := operator_sub e k c (X+Y) Y
  rw [add_sub_cancel_right] at t
  exact (sub_eq_iff_eq_add.mp t.symm)

def operatorMap (e : Frame G) (k : ℕ) (c : ℝ) : VectorField G p →ₗ[ℂ] VectorField G p where
  toFun := operator e k c
  map_add' := operator_add e k c
  map_smul' := operator_smul e k c

omit [AddCommGroup G] in
def testMap (Z : VectorField G 2) : VectorField G 2 →ₗ[ℂ] ℂ where
  toFun := work Z
  map_add' X Y := work_add_right X Y Z
  map_smul' a X := by simp only [work,Pi.smul_apply,inner_smul_right,← mul_sum]; rfl

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
