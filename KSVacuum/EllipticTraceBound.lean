import KSVacuum.EllipticTracePower

/-!
# Spatial and temporal face trace inequalities on a local readback
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k r m N : ℕ} [NeZero N] [NeZero m]
variable {B R α c t H : ℝ} {z y : Site N} {v : Nodes N} {M : Nodes N →ₗ[ℂ] Nodes m}
variable {P Q U V : Slice N} {a : Fin 3}
open MeasureTheory Hessian
variable {g f : AxisMap k} {D : Readback k N m}
variable {j l : Site m} {Z : Finset (Site N)}

namespace Readback

theorem Localized.spatial (w : D.Localized j Z) (hk : 0 < k) (hc : 0 < c)
    (e : scale c ≤ B) (Q U : Slice N) :
    ‖D.spatialFace k c 0 Q U j‖^2 ≤ 8192*B * cellEnergy k c Z Q U := by
  have d := fun t => D.spatial_deriv_at c t Q U j
  have a : Continuous (fun t => D.spatialFace k c t Q U j) :=
    continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have b := D.ring_continuous c Q U j
  rw [left_trace d b,show 8192*B = 2*(4096*B) by ring]
  exact trace_apply (((continuous_id.sub continuous_const).smul b).add a)
    (fun t ht => envelope_power hc e (w.flux hk c t Q U ht))

theorem Localized.electric (w : D.Localized j Z) (c t : ℝ) (r : a ≠ 2) (Q U : Slice N) :
    ‖D.edge a (slabVelocity k c t a Q U) j‖ ≤ envelope k c t Z Q U := by
  have b := w.edge (l := j) (by simp [Grid.zero]) a (slabVelocity k c t a Q U)
  apply b.trans
  unfold envelope
  have H (i : Fin 3) := norm_nonneg (cut Z (slabVelocity k c t i Q U))
  have M := norm_nonneg (cut Z (magnetic k c t Q U))
  rcases show a = 0 ∨ a = 1 by omega with rfl | rfl <;> linarith [H 0,H 1]

theorem Localized.temporal (w : D.Localized j Z) (hk : 0 < k) (hc : 0 < c)
    (e : scale c ≤ B) (r : a ≠ 2) (Q U : Slice N) :
    ‖D.temporalFace k c 1 0 a Q U j‖^2 ≤ 8192*B * cellEnergy k c Z Q U := by
  have b : Continuous (fun t => D.edge a (slabVelocity k c t a Q U) j) :=
    (evaluate j).continuous_of_finiteDimensional.comp (D.edge_continuous c a Q U)
  rw [D.temporal_read_at (Level.full hk) c 0 r,zero_add,show 8192*B = 2*(4096*B) by ring]
  exact trace_apply b (fun t _ => envelope_power hc e (w.electric c t r Q U))

end Readback

end KSVacuum.Uneven.Slab.Elliptic
