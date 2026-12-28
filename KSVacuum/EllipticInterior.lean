import KSVacuum.EllipticEndpoints

/-!
# The electric formula throughout the slab, with both traces taken from inside
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}

theorem slab_velocity_join (hc : 0 < c) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (r : Temporal k c i Q U) :
    joinTrace k c t (slabVelocity k c 0 i Q U) (slabVelocity k c 1 i Q U) -
      (c:ℂ) • (longitudinal k (slopeBridge c (1-t)) i Q +
        longitudinal k (slopeBridge c t) i Q) =
      slabVelocity k c t i Q U := by
  have a := eq_add_of_sub_eq (r.bridged (1-t))
  have b := eq_add_of_sub_eq (r.bridged t)
  rw [joinTrace,slab_velocity_zero,slab_velocity_one,
    map_sub, map_add (radial k N (fun p => bridge t (c*p))),a,b,radial_rotate,radial_rotate,
    slabVelocity,radial_jet hc ht,radial_jet hc (reverse_time ht),sub_sub_cancel]
  simp only [map_add,map_sub,map_neg,Complex.ofReal_sub,Complex.ofReal_one]
  module

theorem electric_eq (hc : 0 < c) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (l : Temporal k c i P Q) (r : Temporal k c i Q U) (u : Temporal k c i U V)
    (a : Spatial k c i P Q U) (b : Spatial k c i Q U V) :
    electric k c t i P Q U V = slabVelocity k c t i Q U := by
  rw [electric,(endpoints l r a).1,(endpoints r u b).2]
  exact slab_velocity_join hc ht r

end KSVacuum.Uneven.Slab.Elliptic
