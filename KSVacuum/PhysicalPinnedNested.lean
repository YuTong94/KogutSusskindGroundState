import KSVacuum.PhysicalPinnedCore

/-!
# Nested kinetic images of the physical spin projections

The electric form on each finite band agrees with its restriction from
every larger band. The squared norms therefore telescope exactly.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Physical.FixedBox.Casimir

open UniformGap (Space)
open Poly
attribute [local instance] KSVacuum.Physical.complete
variable {N : ℕ} [NeZero N]

def kineticSection (v : Space N) (n : ℕ) : Space N :=
  insertBand (kinetic (embed (NeZero.pos N) .physical n) (part n v))

theorem kinetic_part (v : Space N) {j n : ℕ} (h : j ≤ n) :
    part j (kineticSection v n) = kinetic (embed (NeZero.pos N) .physical j) (part j v) := by
  have p : part j (sectionAt n v) = part j v := Subtype.ext (Poly.nested h v.val)
  have t : BandAction (sectionAt n v) (kineticSection v n) :=
    (finite_action (part n v)).band_action
  rw [← t j,p]

theorem kinetic_nested (v : Space N) {j n : ℕ} (h : j ≤ n) :
    proj N j (kineticSection v n).val = (kineticSection v j).val :=
  congrArg Subtype.val (kinetic_part v h)

theorem kinetic_diff (v : Space N) {j n : ℕ} (h : j ≤ n) :
    ‖kineticSection v n - kineticSection v j‖^2 =
      ‖kineticSection v n‖^2 - ‖kineticSection v j‖^2 := by
  let u := (kineticSection v n).val
  let w := (kineticSection v j).val
  have a : proj N j u = w := kinetic_nested v h
  have f : w ∈ Poly.space N j := by
    rw [← a]
    exact proj_member j u
  have e : u - w ∈ (Poly.space N j)ᗮ := by
    rw [← a]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have t := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    ((Submodule.mem_orthogonal _ _).mp e w f)
  rw [add_sub_cancel] at t
  change ‖u - w‖^2 = ‖u‖^2 - ‖w‖^2
  linarith only [t]

end KSVacuum.Physical.FixedBox.Casimir
