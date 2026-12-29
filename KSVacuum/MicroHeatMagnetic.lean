import KSVacuum.MicroHeatSquare
import KSVacuum.PhysicalPotential

/-!
# The spatial action and the actual Kogut–Susskind magnetic multiplier
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {N : ℕ} [NeZero N] (hn : 0 < N) (U : Config N)

include hn

theorem spatial_at (x : SpatialSite N N) (i : Axis) :
    reprQ (squareSpatial U (x,i)) = field hn U (liftSite (spatialSiteEquiv N x)) i :=
  (field_at hn U (spatialSiteEquiv N x,i)).symm

theorem spatial_shift (x : SpatialSite N N) (i j : Axis) :
    reprQ (squareSpatial U (x+spatialStep i,j)) =
      field hn U (move (liftSite (spatialSiteEquiv N x)) i 1) j := by
  change reprQ (U (spatialSiteEquiv N (x+spatialStep i),j)) = _
  rw [spatial_target hn]
  rfl

theorem spatial_plaquette (x : SpatialSite N N) :
    spatialSquare (reprQ ∘ squareSpatial U) x =
      ‖plaquette (field hn U) (liftSite (spatialSiteEquiv N x)) - 1‖^2 := by
  simp only [spatialSquare,Function.comp_apply]
  rw [spatial_at hn U x .x,spatial_at hn U x .y,spatial_shift hn,spatial_shift hn]
  have d {a b : ℍ} (hb : ‖b‖ = 1) : ‖a-b‖ = ‖a*star b-1‖ := by
    rw [← norm_diff_mul hb (a*star b) 1,mul_assoc,star_unit hb,mul_one,one_mul]
  unfold plaquette
  rw [d (by rw [norm_mul,unitary hn U,unitary hn U,one_mul])]

theorem square_potential :
    spatialPotential (squareSpatial U) = 2 * magnetic N (field hn U) := by
  rw [spatialPotential,ambientPotential,magnetic_eq _ (unitary hn U)]
  simp_rw [spatial_plaquette hn]
  exact congrArg (fun t : ℝ => 2*t) (Equiv.sum_comp (spatialSiteEquiv N)
    (fun x => ‖plaquette (field hn U) (liftSite x)-1‖^2))

theorem square_mag : mag hn U = (N:ℝ)^2 * spatialPotential (squareSpatial U) := by
  rw [square_potential hn,mag]
  ring

end KSVacuum.Physical.PW.Micro
