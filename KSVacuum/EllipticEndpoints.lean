import KSVacuum.EllipticVelocity

/-!
# The one-sided traces agree with the two interpolating velocities
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}

theorem center_average (l : Temporal k c i P Q) (r : Temporal k c i Q U) :
    center k c i P Q U =
      (1/2:ℂ) • (slabVelocity k c 0 i Q U + slabVelocity k c 1 i P Q) := by
  have a := eq_add_of_sub_eq l.damped
  have b := eq_add_of_sub_eq r.damped
  rw [center,a,b,slab_velocity_zero,slab_velocity_one]
  simp only [map_sub,map_add,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one]
  module

theorem Spatial.jump (h : Spatial k c i P Q U) :
    (c:ℂ) • component i N Q.force =
      slabVelocity k c 1 i P Q - slabVelocity k c 0 i Q U := by
  rw [h,slab_velocity_zero,slab_velocity_one]
  simp only [map_add,map_smul]
  module

theorem endpoints (l : Temporal k c i P Q) (r : Temporal k c i Q U)
    (h : Spatial k c i P Q U) :
    outgoing k c i P Q U = slabVelocity k c 0 i Q U ∧
    incoming k c i P Q U = slabVelocity k c 1 i P Q := by
  have e : ((c/2:ℝ):ℂ) • component i N Q.force =
      (1/2:ℂ) • (slabVelocity k c 1 i P Q - slabVelocity k c 0 i Q U) := by
    rw [← h.jump,smul_smul,Complex.ofReal_div,Complex.ofReal_ofNat]
    congr 1
    ring
  rw [outgoing,incoming,center_average l r,e]
  constructor <;> module

theorem radial_rotate (k : ℕ) (a : Fin 3) (F : ℝ → ℝ) (v : Nodes N) :
    radial k N F (rotate k a N v) = rotate k a N (radial k N F v) := by
  apply (freq N).injective
  funext x y
  rw [radial_freq,rotate_at,rotate_at,radial_freq,mul_left_comm]

theorem radial_jet (hc : 0 < c) (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (v : Nodes N) :
    radial k N (slopeJet c t) v =
      -(radial k N (slopeBridge c (1-t)) v + radial k N (slopeBridge c t) v) -
      radial k N (fun p => bridge (1-t) (c*p)) (radial k N (slopeDamp c) v) +
      radial k N (fun p => bridge t (c*p)) (radial k N (slopeCosh c) v) := by
  apply (freq N).injective
  funext x y
  simp only [map_add,map_sub,map_neg,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,radial_freq]
  rw [bridge_reflect hc (fineWave_nonneg k x y) ht]
  push_cast
  ring

end KSVacuum.Uneven.Slab.Elliptic
