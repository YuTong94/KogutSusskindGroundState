import KSVacuum.SlabDecompose

/-!
# Adapting spatial changes to the three curvature components
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N m : ℕ} [NeZero N]
variable {a c t : ℝ}
variable {u : Weight (Nodes N)} {v : Weight (Fields N)} {ε : ℝ}

structure Aligned (u : Weight (Nodes N)) (v : Weight (Fields N)) : Prop where
  up : ∀ a x, component a N (v.up x) = u.up (component a N x)
  down : ∀ a x, component a N (v.down x) = u.down (component a N x)

theorem Aligned.flip (l : Aligned u v) : Aligned u.flip v.flip := ⟨l.down,l.up⟩

variable (l : Aligned u v) (h : Changes u v (G k 0 N) ε)
include l h

theorem diff_change (i j : Fin 3) (he : 0 ≤ ε) :
    Changes v u ((difference k i N).comp (component j N)) ε := by
  intro x
  have a := h (component j N x)
  apply le_trans _ (mul_le_mul_of_nonneg_left (component_norm j x) he)
  apply le_trans _ a
  apply le_trans _ (component_norm i _)
  rw [map_sub]
  simp only [conjugated,difference,comp_apply,l.up,l.down]
  exact le_rfl

theorem curl_change (he : 0 ≤ ε) : Changes v u (magneticCurl k N) (2*ε) := by
  intro x
  let X := (difference k 0 N).comp (component 1 N)
  let Y := (difference k 1 N).comp (component 0 N)
  have f : conjugated v u (magneticCurl k N) x - magneticCurl k N x =
      (conjugated v u X x - X x) - (conjugated v u Y x - Y x) := by
    simp only [conjugated,magneticCurl,comp_apply,LinearMap.sub_apply,map_sub,X,Y]
    abel
  rw [f]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (diff_change l h 0 1 he x) (diff_change l h 1 0 he x)).trans_eq
  ring

theorem electric_change (he : 0 ≤ ε) (D : ℂ) (a : Fin 3) :
    Changes v u (electricRoot k D c a N) (√c⁻¹*ε) := by
  intro x
  let X := (difference k a N).comp (component 2 N)
  have e : conjugated v u (electricRoot k D c a N) x - electricRoot k D c a N x =
      ((√c⁻¹:ℝ):ℂ) • -(conjugated v u X x - X x) := by
    simp only [conjugated,electricRoot,electricCurl,X,comp_apply,LinearMap.smul_apply,
      LinearMap.sub_apply,map_smul,map_sub,l.down,u.up_down,smul_sub,smul_neg]
    abel
  rw [e,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    norm_neg,mul_assoc]
  exact mul_le_mul_of_nonneg_left (diff_change l h a 2 he x) (sqrt_nonneg _)

end KSVacuum.Uneven.Slab
