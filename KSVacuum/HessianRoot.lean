import KSVacuum.HessianLinear

/-!
# The principal square root and its actual inverse
-/

noncomputable section
open Finset Real intervalIntegral
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable [DecidableEq I]
open _root_.Unitary
variable {s : H.IsHermitian} {f g : ℝ → ℝ}
open scoped MatrixOrder

theorem sqrt_eval (p : H.PosDef) : CFC.sqrt H = p.isHermitian.cfc Real.sqrt := by
  rw [CFC.sqrt_eq_cfc,cfc_nnreal_eq_real _ _ p.posSemidef.nonneg,p.isHermitian.cfc_eq]
  apply agree
  intro i
  rw [Real.coe_sqrt,Real.coe_toNNReal _ (p.eigenvalues_pos i).le]

theorem root_inverse (p : H.PosDef) :
    (CFC.sqrt H)⁻¹ = p.isHermitian.cfc (fun x => (√x)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [sqrt_eval p,mul_eval]
  apply Eq.trans _ (one_eval p.isHermitian)
  exact agree _ fun i => mul_inv_cancel₀ (sqrt_pos.mpr (p.eigenvalues_pos i)).ne'

theorem root_product (p : H.PosDef) : CFC.sqrt H = H * (CFC.sqrt H)⁻¹ := by
  rw [root_inverse p,sqrt_eval p]
  conv_rhs => lhs; rw [← id_eval p.isHermitian]
  rw [mul_eval]
  apply agree
  intro i
  simp only [id_eq]
  rw [← div_eq_mul_inv,eq_div_iff (sqrt_pos.mpr (p.eigenvalues_pos i)).ne',
    ← sq,sq_sqrt (p.eigenvalues_pos i).le]

def first := average (fun _ => 1) (fun t => t^2)
def second := average (fun t => t^2) (fun _ => 1)

theorem root_expansion (p : H.PosDef) :
    (CFC.sqrt H)⁻¹ = (2/π) • (p.isHermitian.cfc first + p.isHermitian.cfc second) := by
  rw [root_inverse p,add_eval,scale_eval]
  apply agree
  intro i
  have u := p.eigenvalues_pos i
  have e (a : ℝ) (ha : 0 < a) : (√a)⁻¹ = 2/π * (first a + second a) := by
    simp only [first,second,average,one_mul,primary ha,secondary ha,
      arctan_inv_of_pos (sqrt_pos.mpr ha)]
    field_simp
    ring
  exact e _ u

end KSVacuum.Hessian
