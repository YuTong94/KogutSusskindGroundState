import KSVacuum.PWHeatRows
import KSVacuum.PositiveHeat

/-!
# The strictly positive real heat mode and the next level
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Transfer
variable {N m : ℕ} (p : Problem N m)

def decay (i : ℕ) := exp (-20*(p.level i / p.x))

theorem decay_pos (i : ℕ) : 0 < decay p i := exp_pos _

theorem mode_eigen (i : ℕ) : (twenty p).op (p.basisReal i) = decay p i • p.basisReal i := by
  have h := (twenty p).eigen i
  change (twenty p).op (p.basisReal i) = exp (-(20/p.x)*(p.level i-0)) • p.basisReal i at h
  rw [h,sub_zero,neg_div',div_mul_eq_mul_div,mul_div_assoc]
  rfl

theorem positive_mode :
    ∃ w : RealSpace N, 0 ≤ w ∧ (∀ᵐ U ∂law N, 0 < w U) ∧ ‖w‖ = 1 ∧
      (twenty p).op w = decay p 0 • w ∧ ⟪w,p.basisReal 1⟫_ℝ = 0 := by
  obtain ⟨v,hv,hu,h,nz⟩ := p.positive_ground
  let w := realPart N v.val
  have hr : IsReal v := h.mono fun U a => by rw [a,Complex.conj_ofReal]
  have hw : includeReal N w = v.val := hr.recover
  have wa : ∀ᵐ U ∂law N, w U = (v.val U).re := Complex.reCLM.coeFn_compLp _
  have wp : ∀ᵐ U ∂law N, 0 < w U := by
    filter_upwards [wa,h,nz] with U a b c
    rw [a,b,Complex.ofReal_re]
    exact norm_pos_iff.mpr c
  have wn : ‖w‖ = 1 := by rw [← real_norm,hw]; exact hu
  refine ⟨w,(Lp.coeFn_nonneg _).mp (wp.mono fun _ a => a.le),wp,wn,?_⟩
  obtain ⟨z,hz⟩ := p.collinear hv
  have e : (⟪p.basisReal 0,w⟫_ℝ:ℂ) = z := by
    rw [← real_pair,p.basis_include,hw,hz,Submodule.coe_smul_of_tower,inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    change z * ((‖p.vector 0‖:ℝ):ℂ)^2 = _
    rw [p.unit]
    simp
  have g : w = ⟪p.basisReal 0,w⟫_ℝ • p.basisReal 0 := by
    apply real_injective
    rw [map_smul,hw,hz,p.basis_include,Submodule.coe_smul_of_tower,← e]
    exact Complex.coe_smul _ _
  rw [g,map_smul,mode_eigen,smul_comm]
  simp [real_inner_smul_left,orthonormal_iff_ite.mp p.basis_orth]

end KSVacuum.Physical.PW
