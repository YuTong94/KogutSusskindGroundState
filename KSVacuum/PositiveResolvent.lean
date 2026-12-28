import KSVacuum.ResolventMinimum

/-!
# Nonnegative solutions to the implicit heat equation
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

theorem modulus_real {hn : 0 < N} {j : Sector} (w : States hn j) :
    ∃ a : RealSpace N, 0 ≤ a ∧ includeReal N a = (modulus.act w).val := by
  let a := realPart N (modulus.act w).val
  have m : ∀ᵐ U ∂law N, a U = ((modulus.act w).val U).re :=
    Complex.reCLM.coeFn_compLp _
  have g : ∀ᵐ U ∂law N, a U = ‖w.val U‖ := by
    filter_upwards [m,modulus.act_value w] with U b c
    rw [b,c]; rfl
  refine ⟨a,(Lp.coeFn_nonneg _).mp (g.mono fun U e => (norm_nonneg _).trans_eq e.symm),?_⟩
  apply Lp.ext
  filter_upwards [real_value a,g,modulus.act_value w] with U b c d
  rw [b,c,d]
  rfl

theorem modulus_nearer {hn : 0 < N} {j : Sector} (w : States hn j)
    {f : RealSpace N} (hf : 0 ≤ f) :
    ‖(modulus.act w).val - includeReal N f‖^2 ≤ ‖w.val - includeReal N f‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (modulus.act w).val (includeReal N f), Lp.coeFn_sub w.val
    (includeReal N f),modulus.act_value w,real_value f,(Lp.coeFn_nonneg f).mpr hf] with U a b c d e
  change 0 ≤ f U at e
  rw [a,b,Pi.sub_apply,Pi.sub_apply,c,d]
  have k := dist_norm_norm_le (w.val U) (f U:ℂ)
  rw [dist_eq_norm,Complex.norm_real,Real.norm_of_nonneg e] at k
  change ‖(‖w.val U‖:ℂ) - _‖ ≤ _
  rw [← Complex.ofReal_sub,Complex.norm_real]
  exact k

namespace Problem

def InState (v : RealSpace N) := ∃ w : p.State, includeReal N v = w.val

theorem positive_solution {s : ℝ} (hs : 0 < s) {f : RealSpace N} (hf : 0 ≤ f) :
    ∃ w : p.State, p.Resolves s (includeReal N f) w ∧
      ∃ a : RealSpace N, 0 ≤ a ∧ includeReal N a = w.val := by
  obtain ⟨w,h⟩ := p.resolves hs (includeReal N f)
  refine ⟨modulus.act w,fun z => le_trans ?_ (h z),modulus_real w⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (constant_modulus modulus
    (fun z => by simp [modulus]) p.hx p.hm p.u w).2 hs.le) (modulus_nearer w hf)

theorem cost_line (s r : ℝ) (f : Hilbert N) (w : p.State) (i : ℕ) :
    p.cost s f (w+(r:ℂ) • p.vector i) = p.cost s f w +
      (2*r*((1+s*p.level i) * (⟪(p.vector i).val,w.val⟫_ℂ).re - (⟪(p.vector i).val,f⟫_ℂ).re)
        + r^2 * (1+s*p.level i)) := by
  have a := shifted_line p.hm p.x p.u 0 r w (p.vector i)
  rw [shifted_diag,shifted_diag,shifted_diag,shifted,← pair_flip,
    p.eigen,← inner_conj_symm w (p.vector i)] at a
  simp only [zero_mul,sub_zero,Complex.ofReal_zero,Complex.ofReal_re,Complex.conj_re,Complex.re_ofReal_mul] at a
  change p.Q _ = p.Q w + 2*r*(p.level i * (⟪(p.vector i).val,w.val⟫_ℂ).re) +
    r^2 * p.level i at a
  have b : ‖(p.vector i).val‖ = 1 := p.unit i
  rw [cost,cost,a,Submodule.coe_add,Submodule.coe_smul_of_tower,add_sub_right_comm,
    norm_add_sq (𝕜 := ℂ),norm_smul,b,Complex.norm_real,Real.norm_eq_abs,mul_one,sq_abs,
    inner_smul_right,← inner_conj_symm _ (p.vector i).val,inner_sub_right]
  simp only [RCLike.re_to_complex,Complex.re_ofReal_mul,Complex.conj_re,Complex.sub_re]
  ring

end Problem
end KSVacuum.Physical
