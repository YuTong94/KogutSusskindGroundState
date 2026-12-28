import KSVacuum.PWHeatTable
import KSVacuum.PhysicalResidual
import KSVacuum.GaugeHamiltonian

/-!
# Removing the potential at fixed physical time on a lattice coefficient
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Tensor Poly Filter Topology
variable {N m n : ℕ} {x u : ℝ} (hN : 2 ≤ N) (hm : 1 < m)

theorem kinetic_residual (hx : 0 < x) (i : Multi N n) :
    let p := fullProblem hN hm hx (le_refl 0)
    p.KineticResidual (embed p.pos .full n (state p.pos i)) (energy i/2)
      (magneticOp p.pos (state p.pos i).val) := by
  intro p k
  let w := embed p.pos .full n (state p.pos i)
  have h := congrArg conj (p.eigen k w)
  rw [pair_flip,map_mul,Complex.conj_ofReal,inner_conj_symm] at h
  rw [pair, multiplier_apply,show p.u = 0 from rfl,Complex.ofReal_zero,zero_smul,add_zero,
    inner_smul_right,electric_state p.pos i (p.vector k)] at h
  change (p.x:ℂ)/2 * ((energy i:ℂ)*⟪(p.vector k).val,w.val⟫_ℂ) +
    (p.x:ℂ)⁻¹ * ⟪(p.vector k).val,magneticOp p.pos w.val⟫_ℂ =
    (p.level k:ℂ) * ⟪(p.vector k).val,w.val⟫_ℂ at h
  have hx' : (p.x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hx.ne'
  change _ * ⟪(p.vector k).val,w.val⟫_ℂ = _ * ⟪(p.vector k).val,magneticOp p.pos w.val⟫_ℂ
  push_cast
  field_simp at h ⊢
  linear_combination -h

def largeX (j : ℕ) := (j:ℝ)+1

theorem large_pos (j : ℕ) : 0 < largeX j := by unfold largeX; positivity

abbrev vanishing (j : ℕ) := fullProblem hN hm (large_pos j) (le_refl 0)

theorem large_limit : Tendsto (fun j => ((largeX j)^2)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)).inv_tendsto_atTop

theorem height_limit :
    Tendsto (fun j => (vanishing hN hm j).height) atTop (𝓝 0) := by
  simpa only [vanishing,fullProblem,Problem.height,div_eq_mul_inv,mul_zero] using
    large_limit.const_mul (8*(N:ℝ)^4+16*0)

theorem half_energy_nonneg (i : Multi N n) : 0 ≤ energy i / 2 :=
  div_nonneg (sum_nonneg fun _ _ => Poly.weight_nonneg _) (by norm_num)

theorem mode_limit (i : Multi N n) (f : RealSpace N) :
    Tendsto (fun j => ⟪wave N (Tensor.psi i),includeReal N
      (((vanishing hN hm j).physicalHeat (by norm_num : (0:ℝ)<20)).op f)⟫_ℂ)
      atTop (𝓝 ((eigenWeight i:ℂ)*⟪wave N (Tensor.psi i),includeReal N f⟫_ℂ)) := by
  have hn : 0 < N := by omega
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have k := (large_limit.const_mul 20).mul_const
    (‖magneticOp hn (state hn i).val‖^2 + ‖f‖^2)
  rw [mul_zero,zero_mul] at k
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j =>
    (vanishing hN hm j).physical_residual (by norm_num : (0:ℝ)<20)
      (half_energy_nonneg i) (kinetic_residual hN hm (large_pos j) i) f) k

end KSVacuum.Physical.PW
