import KSVacuum.MicroQuadraticPower
import KSVacuum.CoverKernelMicroEnergy
import KSVacuum.RectHomotopyQuadratic

/-!
# The microscopic Hessian is the unit slab assignment at every root

Both endpoint fields vary. The terminal slice includes the temporal links.
Consequently the electric component is the transported velocity, and the
factor one half enters before summing sites or colors.
-/

noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Physical.PW.Micro
open Linearized TreeChart Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r c B β : ℝ} {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A) (u : MicroEuler.Short r) (p : 0 < c) (d : c < r)
  (sf : scale c ≤ B) (w : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
  (D : Responses identityAxis identityAxis c)
include h u p d sf w small

theorem energyAt_quadratic (x : Vert N M T) :
    Tendsto (fun t : ℝ => t⁻¹^2 * energyAt r c (U t) x)
      (𝓝[≠] 0) (𝓝 (childQuadratic D A x)) := by
  obtain ⟨P,W,Z,v⟩ := MicroEuler.joint_variation u p d
    (MicroEuler.first_curve x.2.2 h) (MicroEuler.last_curve x.2.2 h)
  have e : childQuadratic D A x = MicroEuler.quadraticSite c P W (x.1,x.2.1) := by
    rw [childQuadratic]
    simp only [MicroEuler.unit_value p sf w small]
    exact v.integral u p d (x.1,x.2.1)
  rw [e]
  exact MicroEuler.site_limit v.dp v.dw v.initial v.velocity c (x.1,x.2.1)

theorem slab_quadratic :
    Tendsto (fun t : ℝ => t⁻¹^2 *
      ∑ s, MicroEuler.energy r c (plane (U t) s) (back (U t) s))
      (𝓝[≠] 0) (𝓝 (leading D A)) := by
  have e : leading D A = ∑ x, childQuadratic D A x := Finset.sum_comm
  simp only [← energyAt_sum,mul_sum,e]
  exact tendsto_finsetSum univ (fun x _ => energyAt_quadratic h u p d sf w small D x)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
