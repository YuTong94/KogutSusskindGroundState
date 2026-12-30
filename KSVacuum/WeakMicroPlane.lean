import KSVacuum.MicroQuadraticUnit
import KSVacuum.MicroQuadraticBoundary

/-!
# The periodic site energy depends only on the two transported spatial ends
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval ENNReal
namespace KSVacuum.Weak.Gaussian.Micro

open Haar Physical Physical.MicroEuler Haar.Forest.Rect Haar.Forest.Rect.TreeChart
open Uneven Uneven.Slab Uneven.Slab.Elliptic Exhaustion Energy Energy.Flow
open PeriodicGrid.Forms (output prescribed)

open PW.Micro
variable {N T : ℕ} [NeZero N] [NeZero T] {c r B β : ℝ}
  {D : Responses identityAxis identityAxis c}
  {F : PeriodicGrid.Forms.Data T N N} {v : Energy.Lattice}
  {P W Z : PlanePath N N}

/-- Energy of a single colour of a spatial path. -/
def power (c : ℝ) (P W : PlanePath N N) (x : SpatialSite N N) (t : ℝ) :=
  c⁻¹ * (‖extend W t (x,.x)‖^2 + ‖extend W t (x,.y)‖^2) +
    c * ‖planeCurl (extend P t) x‖^2

def siteEnergy (c : ℝ) (P W : PlanePath N N) (x : SpatialSite N N) :=
  (∫ t in (0:ℝ)..1, power c P W x t) / 2

theorem unit_periodic (hc : 0 < c) (sf : scale c ≤ B) (w : Elliptic.Rate B β)
    (small : 2*β ≤ jointExponent B) (D : Responses identityAxis identityAxis c)
    (F : PeriodicGrid.Forms.Data T N N) (v : Energy.Lattice) :
    D.value v (prescribed F) =
      (∫ t in (0:ℝ)..1, framePower (output F) (v.1:ZMod T)
        (v.2.1,v.2.2) c t) / 2 := by
  have fam : PeriodicGrid.Family identityAxis identityAxis N N N N c B β :=
    PeriodicGrid.unit_family hc sf w small
  obtain ⟨U⟩ := PeriodicGrid.Forms.exists_columns fam hc T
  rw [D.periodic_energy (complete_unit hc sf w small) hc fam sf w U,unit_lift]
  simp only [quotientPower,unit_mass]
  rfl

theorem periodic_site (hc : 0 < c) (sf : scale c ≤ B) (w : Elliptic.Rate B β)
    (small : 2*β ≤ jointExponent B) (u : Short r) (d : c < r)
    (h : LinearBoundary c (fieldSlice (output F) (v.1:ZMod T))
      (transportedEnd (output F) (v.1:ZMod T)) P W Z) :
    D.value v (prescribed F) = siteEnergy c P W (v.2.1,v.2.2) := by
  obtain ⟨Q,V,Y,k,b,y⟩ := periodic_boundary (output F) (v.1:ZMod T) hc
  obtain ⟨rfl,rfl⟩ := h.unique k u hc d
  rw [unit_periodic hc sf w small,siteEnergy]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  let s : I := ⟨t,ht⟩
  change _ = power c P W _ (s : ℝ)
  rw [power,extend_val,extend_val,b,y,corrected_curl]
  rfl

end KSVacuum.Weak.Gaussian.Micro
