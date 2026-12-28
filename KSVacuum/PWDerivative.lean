import KSVacuum.PWLipschitz
import KSVacuum.PWFiltration

/-!
# Bounds for derivatives along arbitrary differentiable one-link paths
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Filter Tensor Test
variable {n : ℕ} {γ : ℝ → GroupQ} {x : ℝ} {v : ℍ}

theorem poly_path (h : HasDerivAt (fun t => reprQ (γ t)) v x)
    {f : Functions₁} (hf : f ∈ polys n) :
    DifferentiableAt ℝ (fun t => f (γ t)) x := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d,_,rfl⟩ := hy
    have k (i : Fin 4) : DifferentiableAt ℝ (fun t => letter (frame4 i) (γ t)) x :=
      ((DifferentiableAt.inner ℝ (differentiableAt_const (frame4 i))
        h.differentiableAt).hasDerivAt.ofReal_comp).differentiableAt
    have g := DifferentiableAt.finsetProd (u := univ) (fun i _ => (k i).fun_pow (d i))
    convert g using 1
    funext t
    simp only [power,prod_apply,pow_apply,Finset.prod_apply]
  | zero => exact differentiableAt_const _
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_mul _

theorem derivative (r s : At n) (h : HasDerivAt (fun t => reprQ (γ t)) v x) :
    ∃ d : ℂ, HasDerivAt (fun t => psi r s (γ t)) d x ∧
      ‖d‖ ≤ Real.sqrt ((n:ℝ)+1)*n*‖v‖ := by
  obtain ⟨g,hg,e⟩ := psi_mem r s
  have hd := (poly_path h hg).hasDerivAt
  simp_rw [e] at hd
  refine ⟨_,hd,le_of_tendsto_of_tendsto hd.tendsto_slope.norm
    (h.tendsto_slope.norm.const_mul _) ?_⟩
  filter_upwards with t
  simp only [slope_def_module,norm_smul]
  rw [mul_left_comm (Real.sqrt _ * _)]
  exact mul_le_mul_of_nonneg_left (psi_lip _ _ r s) (norm_nonneg _)

theorem unit_deriv (r s : At n) (h : HasDerivAt (fun t => reprQ (γ t)) v x) (hv : ‖v‖ = 1) :
    ‖deriv (fun t => psi r s (γ t)) x‖ ≤ (n+1:ℝ) * Real.sqrt ((n:ℝ)+1) := by
  obtain ⟨d,hd,k⟩ := derivative r s h
  rw [hd.deriv]
  rw [hv,mul_one,mul_comm] at k
  exact k.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end KSVacuum.Physical.PW
