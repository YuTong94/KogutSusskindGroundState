import KSVacuum.SlabKernel
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean spaces for the slab saddle system
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap


abbrev Nodes (N : ℕ) := EuclideanSpace ℂ (ZMod N × ZMod N)
abbrev Fields (N : ℕ) := EuclideanSpace ℂ (Fin 3 × ZMod N × ZMod N)

def node (N : ℕ) : Nodes N ≃ₗ[ℂ] CPlane N where
  toFun x i j := x (i,j)
  invFun u := WithLp.toLp 2 fun i => u i.1 i.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def field (N : ℕ) : Fields N ≃ₗ[ℂ] Channels N where
  toFun x a i j := x (a,i,j)
  invFun u := WithLp.toLp 2 fun i => u i.1 i.2.1 i.2.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem node_norm (x : Nodes N) : ‖x‖^2 = weight (node N x) := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

theorem field_norm (x : Fields N) : ‖x‖^2 = volume (field N x) := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

theorem node_inner (x y : Nodes N) :
    ⟪x,y⟫_ℂ = ∑ i, ∑ j, conj (node N x i j)*node N y i j := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,RCLike.inner_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem field_inner (x y : Fields N) :
    ⟪x,y⟫_ℂ = ∑ a, ∑ i, ∑ j, conj (field N x a i j)*field N y a i j := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,RCLike.inner_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_comm _ _

theorem field_frequency (x y : Fields N) :
    (N:ℂ)^2 * ⟪x,y⟫_ℂ = ∑ i, ∑ j, dot (modes N (field N x) i j) (modes N (field N y) i j) := by
  have a (w : Fields N) (i j : ZMod N) (b : Fin 3) :
      modes N (field N w) i j b = spectrum N (field N w b) i j := rfl
  simp only [field_inner,Fin.sum_univ_three,dot,a,sum_add_distrib,spectrum_pair,mul_add]

end KSVacuum.Uneven.Slab
