import KSVacuum.CoverKernelSemigroupTotal
import KSVacuum.CoverKernelSemigroupUniform
import KSVacuum.HaarKernel

/-!
# Identifying a continuous eigenkernel with the measurable physical heat density
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

open Function (uncurry)
variable {N m : ℕ} (p : Problem N m) (hp : p.j = .full) {t : ℝ} (ht : 0 < t)
  {F : FieldKernel (Edge N)} (h : Continuous (uncurry F))
  (e : ∀ k, operator h (p.vector k).val = exp (-t*p.level k) • (p.vector k).val)

include e

theorem tested_row (k : ℕ) :
    ∀ᵐ U ∂law N, ⟪row h U,(p.vector k).val⟫_ℂ =
      ⟪includeReal N (p.kernel ht U),(p.vector k).val⟫_ℂ := by
  have d : operator h (p.vector k).val = includeReal N (p.heatOp ht (p.basisReal k)) := by
    rw [e,p.heat_mode,map_smul,p.basis_include]
    rfl
  have b : ∀ᵐ U ∂law N, p.heatOp ht (p.basisReal k) U =
      ⟪p.kernel ht U,p.basisReal k⟫_ℝ :=
    (p.heatExpansion ht 0).action (p.basisReal k)
  have a : ∀ᵐ U ∂law N, operator h (p.vector k).val U = ⟪row h U,(p.vector k).val⟫_ℂ :=
    wave_value (output h (p.vector k).val)
  filter_upwards [a,b,real_value (p.heatOp ht (p.basisReal k))] with U u v w
  rw [← u,d,w,v,← p.basis_include k,real_pair]

include hp in
theorem density_agrees :
    uncurry (p.density ht) =ᵐ[(law N).prod (law N)] uncurry F := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (p.density_measurable ht)
    h.measurable)).mpr
  filter_upwards [p.density_agrees ht,ae_all_iff.mpr (tested_row p ht h e)] with U a b
  have d : includeReal N (p.kernel ht U) = row h U := by
    apply sub_eq_zero.mp
    apply modes_total p hp
    intro k
    have z := congrArg conj (b k)
    rw [inner_conj_symm,inner_conj_symm] at z
    rw [inner_sub_right,z,sub_self]
  have c : ∀ᵐ V ∂law N, row h U V = (F U V:ℂ) := wave_value ((complexKernel h).curry U)
  filter_upwards [a,c,real_value (p.kernel ht U)] with V j k l
  change p.density ht U V = F U V
  rw [j]
  apply Complex.ofReal_injective
  rw [← l,d,k]

end KSVacuum.Physical.PW.Micro.Evolution
