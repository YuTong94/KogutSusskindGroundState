import KSVacuum.EllipticIntermediate

/-!
# Tangential pairings and the adjoint curl in physical coordinates
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}

def tangent (v : Fields N) (a : Fin 3) := component a N v

def pair2 (u v : Fin 3 → Nodes N) := ⟪u 0,v 0⟫_ℂ + ⟪u 1,v 1⟫_ℂ

theorem pair2_field (u v : Fields N) :
    pair2 (tangent u) (tangent v) + ⟪component 2 N u,component 2 N v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [field_inner,Fin.sum_univ_three]
  simp only [pair2,tangent,node_inner]
  rfl

theorem pair2_rotate (k : ℕ) (u : Fields N) (v : Nodes N) :
    pair2 (tangent u) (fun a => rotate k a N v) = ⟪magneticCurl k N u,v⟫_ℂ := by
  have m : component 2 N (adjoint (magneticCurl k N) v) = 0 := by
    apply (freq N).injective
    funext a b
    rw [map_zero]
    change freq N (rotate k 2 N v) a b = (0:ℂ)
    rw [rotate_at]
    exact zero_mul _
  rw [← adjoint_inner_right,← pair2_field,m,inner_zero_right,add_zero]
  rfl

theorem curl_gradient (k : ℕ) (u : Nodes N) :
    magneticCurl k N (G k 0 N u) = 0 := by
  apply (freq N).injective
  funext i j
  rw [mag_freq 0,G_apply,modes_gradient,map_zero]
  simp only [spatial,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  ring

theorem pair2_gradient (k : ℕ) (u v : Nodes N) :
    pair2 (fun a => difference k a N u) (fun a => rotate k a N v) = 0 := by
  have a := pair2_rotate k (G k 0 N u) v
  rw [curl_gradient,inner_zero_left] at a
  exact a

theorem pair2_left_add (u v w : Fin 3 → Nodes N) :
    pair2 (fun a => u a + v a) w = pair2 u w + pair2 v w := by
  simp only [pair2,inner_add_left]
  ring

theorem pair2_right_add (u v w : Fin 3 → Nodes N) :
    pair2 u (fun a => v a + w a) = pair2 u v + pair2 u w := by
  simp only [pair2,inner_add_right]
  ring

theorem pair2_right_sub (u v w : Fin 3 → Nodes N) :
    pair2 u (fun a => v a - w a) = pair2 u v - pair2 u w := by
  simp only [pair2,inner_sub_right]
  ring

theorem pair2_right_smul (u v : Fin 3 → Nodes N) (t : ℂ) :
    pair2 u (fun a => t • v a) = t * pair2 u v := by
  simp only [pair2,inner_smul_right,mul_add]

theorem gradient_velocity (k : ℕ) (c t : ℝ) (z : Nodes N) (Q U : Slice N) :
    pair2 (fun a => difference k a N z) (fun a => slabVelocity k c t a Q U) =
      pair2 (fun a => difference k a N z) (fun a => velocity k a Q U) := by
  unfold slabVelocity
  rw [pair2_right_add,pair2_gradient,add_zero]

end KSVacuum.Uneven.Slab.Elliptic
