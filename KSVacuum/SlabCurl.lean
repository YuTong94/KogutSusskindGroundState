import KSVacuum.SlabMagnetic

/-!
# Local components of the three-dimensional linear curvature
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N m : ℕ} [NeZero N]
variable {a c t : ℝ}

def component (a : Fin 3) (N : ℕ) : Fields N →ₗ[ℂ] Nodes N where
  toFun x := (node N).symm (field N x a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem component_norm (a : Fin 3) (x : Fields N) : ‖component a N x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [node_norm,field_norm]
  exact single_le_sum (f := fun j => weight (field N x j))
    (fun j _ => by unfold weight; positivity) (mem_univ a)

def difference (k : ℕ) (a : Fin 3) (N : ℕ) :=
  (component a N).comp (G k 0 N)

def magneticCurl (k N : ℕ) :=
  (difference k 0 N).comp (component 1 N) - (difference k 1 N).comp (component 0 N)

def electricCurl (k : ℕ) (D : ℂ) (a : Fin 3) (N : ℕ) :=
  D • component a N - (difference k a N).comp (component 2 N)

theorem component_freq (a : Fin 3) (x : Fields N) (i j : ZMod N) :
    freq N (component a N x) i j = modes N (field N x) i j a := rfl

theorem diff_freq (k : ℕ) (a : Fin 3) (x : Nodes N) (i j : ZMod N) :
    freq N (difference k a N x) i j = freq N x i j * symbol k 0 i j a := by
  rw [difference,comp_apply,component_freq,G_apply,modes_gradient]
  rfl

theorem mag_freq (D : ℂ) (x : Fields N) (i j : ZMod N) :
    freq N (magneticCurl k N x) i j = spatial (symbol k D i j) (modes N (field N x) i j) := by
  simp only [magneticCurl,LinearMap.sub_apply,comp_apply,map_sub,Pi.sub_apply,
    diff_freq,component_freq,spatial]
  rw [mul_comm,mul_comm (modes N (field N x) i j 0)]
  rfl

theorem elec_freq (D : ℂ) (a : Fin 3) (x : Fields N) (i j : ZMod N) :
    freq N (electricCurl k D a N x) i j =
      D * modes N (field N x) i j a - symbol k 0 i j a * modes N (field N x) i j 2 := by
  simp only [electricCurl,LinearMap.sub_apply,LinearMap.smul_apply,comp_apply,map_sub,
    map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,diff_freq,component_freq]
  rw [mul_comm (modes N (field N x) i j 2)]

end KSVacuum.Uneven.Slab
