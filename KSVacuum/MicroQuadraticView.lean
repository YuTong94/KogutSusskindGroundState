import KSVacuum.MicroQuadraticRoot
import KSVacuum.MicroLocalReach

/-!
# The local projection of the two Dirichlet paths onto the starting square
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace Locality

variable {x : SpatialSite N M} {p q : RealPath N M} {L : ℝ}

def view (x : SpatialSite N M) (p : RealPath N M) : RealPath N M :=
  ⟨fun t e => if NearSite x 1 e.1 then p t e else 0, continuous_pi (fun e => by
    by_cases h : NearSite x 1 e.1
    · simp only [ite_eq_left h]
      exact (continuous_apply e).comp p.continuous
    simp only [ite_eq_right h]
    exact continuous_const)⟩

theorem view_at {e : SpatialEdge N M} (h : NearSite x 1 e.1) (p : RealPath N M) :
    coordinate e (view x p) = coordinate e p := by
  apply ContinuousMap.ext
  intro t
  change (if NearSite x 1 e.1 then p t e else 0) = _
  rw [ite_eq_left h]
  rfl

theorem view_square (x : SpatialSite N M) (p : RealPath N M) :
    squarePath x (view x p) = squarePath x p := by
  have z := NearSite.refl x 0
  rw [squarePath,view_at (e := (x,.x)) z.succ,view_at (e := (x,.y)) z.succ,
    view_at (e := (x + spatialStep .x,.y)) (z.plus .x),
    view_at (e := (x + spatialStep .y,.x)) (z.plus .y)]
  rfl

theorem view_site (x : SpatialSite N M) (c : ℝ) (p w : RealPath N M) :
    siteAction c (view x p) (view x w) x = siteAction c p w x := by
  have j (i : Axis) := view_at (e := (x,i)) (NearSite.refl x 1) w
  simp only [siteAction,view_square,j]

theorem view_norm (x : SpatialSite N M) (p : RealPath N M) : ‖view x p‖ ≤ ‖p‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg p)).mpr fun t =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun e => ?_
  change ‖if NearSite x 1 e.1 then p t e else 0‖ ≤ ‖p‖
  split
  · exact (norm_le_pi_norm (p t) e).trans (p.norm_coe_le_norm t)
  rw [norm_zero]
  exact norm_nonneg _

theorem view_sub (b : 0 ≤ L)
    (h : ∀ e : SpatialEdge N M, NearSite x 1 e.1 → ∀ t, ‖p t e-q t e‖ ≤ L) :
    ‖view x p - view x q‖ ≤ L := by
  refine (ContinuousMap.norm_le _ b).mpr fun t =>
    (pi_norm_le_iff_of_nonneg b).mpr fun e => ?_
  change ‖(if NearSite x 1 e.1 then p t e else 0) -
    (if NearSite x 1 e.1 then q t e else 0)‖ ≤ L
  split
  · exact h e (by assumption) t
  simpa

end Locality

end KSVacuum.Physical.MicroEuler
