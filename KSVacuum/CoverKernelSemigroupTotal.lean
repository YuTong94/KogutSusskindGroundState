import KSVacuum.CoverKernelSemigroupStrong
import KSVacuum.PWHeatLimit

/-!
# Completeness of the full Hamiltonian modes in the ambient Haar space
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

variable {N m : ℕ} (p : Problem N m) (hp : p.j = .full)

theorem orthogonal_state {w : Hilbert N} (h : ∀ k, ⟪(p.vector k).val,w⟫_ℂ = 0)
    (v : p.State) : ⟪v.val,w⟫_ℂ = 0 := by
  have e := (p.converges v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := w))
  simp only [Problem.prefixSum,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    sum_inner,inner_smul_left,h,mul_zero,sum_const_zero] at e
  exact tendsto_nhds_unique e tendsto_const_nhds

include hp

theorem modes_total {w : Hilbert N} (h : ∀ k, ⟪(p.vector k).val,w⟫_ℂ = 0) : w = 0 := by
  have z (n : ℕ) (i : Multi N n) : coeff i w = 0 := by
    let v : p.State := ⟨mode i,by
      rw [hp]
      exact (Poly.embed p.pos .full n (state p.pos i)).property⟩
    exact orthogonal_state p h v
  have e : Compared w 0 := by
    intro n i
    rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,Complex.zero_re]
  exact norm_le_zero_iff.mp (by simpa only [norm_zero] using e.norm p.pos)

theorem row_ext {v w : RealSpace N}
    (h : ∀ k, ⟪v,p.basisReal k⟫_ℝ = ⟪w,p.basisReal k⟫_ℝ) : v = w := by
  apply real_injective
  apply sub_eq_zero.mp
  apply modes_total p hp
  intro k
  rw [inner_sub_right,p.basis_coefficient,p.basis_coefficient,
    real_inner_comm v _,real_inner_comm w _,h,sub_self]

end KSVacuum.Physical.PW.Micro.Evolution
