import KSVacuum.CoverKernelFineBack

/-!
# Identifying a one-step density with its exact microscopic ring product
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Physical.PW.Micro Mesh.MicroSlice
open scoped ENNReal
variable {N T m k l : ℕ} [NeZero N] [NeZero T] [NeZero l]
  (K : (SpatialEdge N N → GroupQ) → (SpatialEdge N N → GroupQ) → ℝ)
  (hn : 0 < N) (F : Config N → Config N → Gauge N → ℝ≥0∞)
  (s : ∀ U V v, F U V v =
    ENNReal.ofReal (K (squareSpatial U) (squareSpatial (transform hn v V))))

include s

omit [NeZero l] in
theorem local_cycle (U : Rect.Edge N N T → GroupQ) :
    cycle F U = density K U := by
  let p := (ringBonds N T).symm ((latticeBonds N T).symm U)
  have b : bondsOf p = U := by simp only [bondsOf,p,MeasurableEquiv.apply_symm_apply]
  refine Eq.trans (show cycle F U =
    ∏ t : Fin T, F (p t).1 (p (finRotate _ t)).1 (p t).2 from rfl) ?_
  rw [← b,density,← (ZMod.finEquiv T).toEquiv.prod_comp
    (fun t => ENNReal.ofReal (K (plane (bondsOf p) t) (back (bondsOf p) t)))]
  refine prod_congr rfl fun t _ => ?_
  exact (s _ _ _).trans (congrArg₂ (fun u v => ENNReal.ofReal (K u v))
    (front_plane p t).symm (back_plane p t hn).symm)

theorem local_law (e : T = l*(k+1)) :
    MeasurePreserving (flatten N e)
      ((baseLaw N l k).withDensity (extended (micro F k)))
      ((product probability (Rect.Edge N N T)).withDensity (density K)) :=
  weighted (flatten_law e) fun z => (flatten_density F e z).trans (local_cycle K hn F s _)

end KSVacuum.Haar.Forest.Rect.Slices
