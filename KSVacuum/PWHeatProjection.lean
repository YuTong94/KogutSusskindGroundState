import KSVacuum.PWHeatLimit

/-!
# Passing the kinetic limit to a finite projection of the test function
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Tensor Poly Filter Topology
variable {N m n : ℕ} {x u : ℝ} (hN : 2 ≤ N) (hm : 1 < m)

theorem projection_wave (hn : 0 < N) (n : ℕ) (v : Hilbert N) :
    proj N n v = ∑ i : Multi N n, ⟪wave N (Tensor.psi i),v⟫_ℂ • wave N (Tensor.psi i) := by
  let w : band hn .full n := ⟨proj N n v,proj_member _ _,smooth_of_mem hn (proj_member _ _)⟩
  have e := congrArg Subtype.val ((fullBasis hn n).sum_repr w)
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,OrthonormalBasis.repr_apply_apply,
    fullBasis_apply] at e
  refine e.symm.trans (sum_congr rfl fun i _ => ?_)
  have k : v - proj N n v ∈ (space N n)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have h := (Submodule.mem_orthogonal _ _).mp k _ (state hn i).property.1
  rw [inner_sub_right,sub_eq_zero] at h
  change _ = ⟪(state hn i).val,v⟫_ℂ • _
  rw [h]
  rfl

def freeTest (n : ℕ) (f g : RealSpace N) : ℂ :=
  ∑ i : Multi N n, ⟪includeReal N g,wave N (Tensor.psi i)⟫_ℂ *
    ((eigenWeight i:ℂ)*⟪wave N (Tensor.psi i),includeReal N f⟫_ℂ)

theorem projected_limit (n : ℕ) (f g : RealSpace N) :
    Tendsto (fun j => ⟪proj N n (includeReal N g),includeReal N
      (((vanishing hN hm j).physicalHeat (by norm_num : (0:ℝ)<20)).op f)⟫_ℂ)
      atTop (𝓝 (freeTest n f g)) := by
  have hn : 0 < N := by omega
  simp_rw [projection_wave hn,sum_inner,inner_smul_left,inner_conj_symm]
  exact tendsto_finsetSum _ (fun i _ => (mode_limit hN hm i f).const_mul _)

end KSVacuum.Physical.PW
