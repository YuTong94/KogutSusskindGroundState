import KSVacuum.PhysicalSlab

/-!
# Testing the resolvent equation on the entire form domain
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

namespace Problem
variable {s : ℝ} {v : Hilbert N}

variable {f g : RealSpace N} {c : ℝ}

theorem cost_direction (s r : ℝ) (f : Hilbert N) (w z : p.State) :
    p.cost s f (w+(r:ℂ) • z) = p.cost s f w +
      (2*r*((⟪z.val,w.val⟫_ℂ).re + s * (pair p.hm p.x p.u z w).re - (⟪z.val,f⟫_ℂ).re)
        + r^2 * (‖z.val‖^2+s*p.Q z)) := by
  have a := shifted_line p.hm p.x p.u 0 r w z
  rw [shifted_diag,shifted_diag,shifted_diag,shifted] at a
  simp only [zero_mul,sub_zero,Complex.ofReal_zero,Complex.ofReal_re] at a
  change p.Q _ = p.Q w + 2*r*(pair p.hm p.x p.u z w).re + r^2 * p.Q z at a
  rw [cost,cost,a,Submodule.coe_add,Submodule.coe_smul_of_tower,add_sub_right_comm,
    norm_add_sq (𝕜 := ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    inner_smul_right,← inner_conj_symm _ z.val,inner_sub_right]
  simp only [RCLike.re_to_complex,Complex.re_ofReal_mul,Complex.conj_re,Complex.sub_re]
  ring

theorem weak_resolve {w : p.State} (hs : 0 < s) (hw : p.Resolves s v w) (z : p.State) :
    (⟪z.val,w.val⟫_ℂ).re + s * (pair p.hm p.x p.u z w).re = (⟪z.val,v⟫_ℂ).re := by
  apply sub_eq_zero.mp
  have hn : 0 ≤ p.Q z := nonnegative p.pos p.hm p.hx p.hu z
  apply linear_zero (by positivity : 0 ≤ ‖z.val‖^2 + s*p.Q z)
  intro r
  have b := hw (w + (r:ℂ) • z)
  rw [p.cost_direction] at b
  linarith only [b]

def Step (s c : ℝ) (f g : RealSpace N) :=
  0 ≤ g ∧ ∃ w : p.State, includeReal N g = w.val ∧ ∀ z : p.State,
    (1+s*c) * (⟪z.val,w.val⟫_ℂ).re + s * (pair p.hm p.x p.u z w).re =
      (⟪z.val,includeReal N f⟫_ℂ).re

theorem step_exists (hs : 0 < s) (hc : 0 ≤ c) (hf : 0 ≤ f) : ∃ g, p.Step s c f g := by
  have k : 0 < 1+s*c := by positivity
  have hh : 0 ≤ (1+s*c)⁻¹ • f := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf,Lp.coeFn_smul (1+s*c)⁻¹ f] with U hu e
    rw [e,Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg (by positivity) hu
  obtain ⟨w,e,g,hg,b⟩ := p.positive_solution (show 0 < s/(1+s*c) by positivity) hh
  refine ⟨g,hg,w,b,fun z => ?_⟩
  have r := p.weak_resolve (by positivity) e z
  rw [map_smul,← algebraMap_smul ℂ (1+s*c)⁻¹ (includeReal N f),
    RCLike.algebraMap_eq_ofReal,RCLike.ofReal_eq_complex_ofReal,inner_smul_right,Complex.re_ofReal_mul] at r
  field_simp at r
  linarith

theorem step_coefficient (h : p.Step s c f g) (hs : 0 < s) (hc : 0 ≤ c) (i : ℕ) :
    ⟪p.basisReal i,g⟫_ℝ = (1+s*(p.level i+c))⁻¹ * ⟪p.basisReal i,f⟫_ℝ := by
  obtain ⟨w,e,k⟩ := h.2
  have r := k (p.vector i)
  rw [← pair_flip,p.eigen,← inner_conj_symm w (p.vector i),Complex.conj_re,
    Complex.re_ofReal_mul,Complex.conj_re] at r
  change (1+s*c) * (⟪(p.vector i).val,w.val⟫_ℂ).re +
    s * (p.level i * (⟪(p.vector i).val,w.val⟫_ℂ).re) = _ at r
  rw [← e,p.basis_coefficient,p.basis_coefficient,Complex.ofReal_re,Complex.ofReal_re] at r
  have a := p.nonneg i
  field_simp
  linarith

end Problem
end KSVacuum.Physical
