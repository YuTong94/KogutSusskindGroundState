import KSVacuum.PositiveResolvent

/-!
# Resolvent coefficients and their nonnegative iterates
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

namespace Problem
variable {s : ℝ} {v : Hilbert N}

variable {f g : RealSpace N}

theorem resolve_once (hs : 0 < s) (hf : 0 ≤ f) :
    ∃ a : RealSpace N, 0 ≤ a ∧ p.InState a ∧ ∀ i,
      ⟪p.basisReal i,a⟫_ℝ = (1+s*p.level i)⁻¹ * ⟪p.basisReal i,f⟫_ℝ := by
  obtain ⟨w,hw,a,ha,e⟩ := p.positive_solution hs hf
  refine ⟨a,ha,⟨w,e⟩,fun i => ?_⟩
  have hi := p.nonneg i
  have t : (1+s*p.level i) * (⟪(p.vector i).val,w.val⟫_ℂ).re -
      (⟪(p.vector i).val,includeReal N f⟫_ℂ).re = 0 := by
    apply linear_zero (by positivity : 0 ≤ 1+s*p.level i)
    intro r
    have b := hw (w + (r:ℂ) • p.vector i)
    rw [p.cost_line] at b
    linarith only [b]
  rw [← e,p.basis_coefficient,p.basis_coefficient,Complex.ofReal_re,Complex.ofReal_re] at t
  have e := sub_eq_zero.mp t
  rw [← e,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem resolve_power (hs : 0 < s) (hf : 0 ≤ f) (n : ℕ) (hn : 0 < n) :
    ∃ a : RealSpace N, 0 ≤ a ∧ p.InState a ∧ ∀ i,
      ⟪p.basisReal i,a⟫_ℝ = ((1+s*p.level i)^n)⁻¹ * ⟪p.basisReal i,f⟫_ℝ := by
  induction n,hn using Nat.le_induction with
  | base => simpa using p.resolve_once hs hf
  | succ n hn ih =>
    obtain ⟨b,hb,_,t⟩ := ih
    obtain ⟨a,ha,k,e⟩ := p.resolve_once hs hb
    refine ⟨a,ha,k,fun i => ?_⟩
    rw [e,t,pow_succ,mul_inv_rev,← mul_assoc]

theorem state_prefix (e : p.InState f) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, ⟪p.basisReal i,f⟫_ℝ • p.basisReal i)
      atTop (𝓝 f) := by
  obtain ⟨w,k⟩ := e
  have eq (n : ℕ) : includeReal N (∑ i ∈ Finset.range n, ⟪p.basisReal i,f⟫_ℝ • p.basisReal i) =
      (p.prefixSum n w).val := by
    rw [map_sum,prefixSum,Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,p.basis_include,Submodule.coe_smul_of_tower]
    change _ = ⟪(p.vector i).val,w.val⟫_ℂ • _
    rw [← k,p.basis_coefficient,Complex.coe_smul]
    rfl
  have hd (a : RealSpace N) : dist a f = dist (includeReal N a) w.val := by
    rw [← k,dist_eq_norm,dist_eq_norm,← map_sub,real_norm]
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [hd,eq]
  exact tendsto_iff_dist_tendsto_zero.mp (p.converges w)

end Problem
end KSVacuum.Physical
