import KSVacuum.ColourRotation
import KSVacuum.OscillatorGap
import KSVacuum.SmoothSeed

/-!
# An orthonormal angular frame after any vertex gauge transformation
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 110000
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

abbrev Tangent (N : ℕ) := EuclideanSpace ℝ (Generator N)

def twist : Tangent N →ₗ[ℝ] Links where
  toFun a v i := Oscillator.Colour.turn (g (lattice hn v)) (angularField hn a.ofLp v i)
  map_add' a b := by
    funext v i
    change Oscillator.Colour.turn _ (angularField hn (a.ofLp+b.ofLp) v i) = _
    rw [map_add,Pi.add_apply,Pi.add_apply,map_add]
    rfl
  map_smul' c a := by
    funext v i
    change Oscillator.Colour.turn _ (angularField hn (c • a.ofLp) v i) = _
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,map_smul]
    rfl

theorem twist_angular (a : Tangent N) : Angular (twist hn g a) := by
  intro v i
  exact (turn_re (g (lattice hn v)) (angularField hn a.ofLp v i)).trans (angularField_skew hn a.ofLp v i)

theorem twist_periodic (a : Tangent N) : Periodic N (twist hn g a) := by
  intro v i
  funext j
  change Oscillator.Colour.turn (g (lattice hn _)) (angularField hn a.ofLp _ _) =
    Oscillator.Colour.turn (g (lattice hn _)) (angularField hn a.ofLp _ _)
  rw [lattice_periodic hn v i,angularField_periodic hn _ v i]

theorem twist_mass (a : Tangent N) : totalMass N (twist hn g a) = ‖a‖^2 := by
  have p (v : Site) (i : Axis) : ‖twist hn g a v i‖ = ‖angularField hn a.ofLp v i‖ :=
    (Oscillator.Colour.turn _).norm_map _
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  rw [← angularField_energy hn a.ofLp]
  simp only [totalMass,mass,component,siteSum,p]
  rfl

theorem turn_cancel (p : GroupQ) (a : ℍ) : Oscillator.Colour.turn p (Oscillator.Colour.turn p⁻¹ a) = a := by
  have e : reprQ p⁻¹ = star (reprQ p) := rfl
  change reprQ p * (reprQ p⁻¹ * a * star (reprQ p⁻¹)) * star (reprQ p) = _
  rw [e,star_star,← mul_assoc,← mul_assoc,unit_star (repr_unit p),one_mul,
    mul_assoc,unit_star (repr_unit p),mul_one]

theorem twist_onto {A : Links} (hp : Periodic N A) (ha : Angular A) :
    ∃ a, twist hn g a = A := by
  let Z := fun v i => Oscillator.Colour.turn (g (lattice hn v))⁻¹ (A v i)
  let a : Tangent N := WithLp.toLp 2 fun j => part (Z (liftSite j.2.1) j.1) j.2.2
  have e (v : Site) (i : Axis) : angularField hn a.ofLp v i = Z v i := by
    have z : (Z v i).re = 0 := (turn_re (g (lattice hn v))⁻¹ (A v i)).trans (ha v i)
    have t : Z (liftSite (lattice hn v)) i = Z v i := by
      unfold Z
      rw [lattice_at,show A (liftSite (lattice hn v)) = A v from hp.restrict hn v]
    change (⟨0,(Z (liftSite (lattice hn v)) i).imI,(Z (liftSite (lattice hn v)) i).imJ,
      (Z (liftSite (lattice hn v)) i).imK⟩ : ℍ) = _
    rw [t]
    exact Quaternion.ext _ _ z.symm rfl rfl rfl
  refine ⟨a,?_⟩
  funext v i
  change Oscillator.Colour.turn _ (angularField hn a.ofLp v i) = _
  rw [e]
  exact turn_cancel _ _

end KSVacuum.Physical.Slice
