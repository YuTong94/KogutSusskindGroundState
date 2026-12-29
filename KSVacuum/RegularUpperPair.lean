import KSVacuum.RegularUpperAdjacent

/-!
# The two consecutive planes in the instantaneous temporal frame are Haar independent
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro TreeChart.RegularAction
open scoped ENNReal
namespace MicroSlice
variable {N M T : ℕ} {a c θ : ℝ}
  (U : Edge N M T → GroupQ) (t : ZMod T) (x : SpatialSite N M) (i : Axis)

variable [NeZero N] [NeZero M] [NeZero T]

abbrev planeLaw (N M : ℕ) [NeZero N] [NeZero M] :=
  product probability (SpatialEdge N M)

theorem pair_law (h : 2 ≤ T) :
    MeasurePreserving (fun U : Edge N M T → GroupQ => (plane U t,back U t))
      (product probability (Edge N M T)) ((planeLaw N M).prod (planeLaw N M)) := by
  let frame := fun y : Remaining N M t → GroupQ =>
    fun i : SpatialEdge N M => y (alongTime t (point i.1 t))
  let last := fun y : Remaining N M t → GroupQ =>
    fun i : SpatialEdge N M => y (alongTime t (point i.1 t + step (axis i.2)))
  have f : Measurable frame := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have g : Measurable last := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have a := split_selected (horizontal (N := N) (M := M) (t+1)) (horizontal_injective _)
  have b := (dependent_frames probability f g).comp a
  have p := measurePreserving_snd.comp
    (split_selected (before (N := N) (M := M) h t) (before_injective t h))
  exact (p.prod (MeasurePreserving.id (planeLaw N M))).comp b

variable {K J : (SpatialEdge N M → GroupQ) → (SpatialEdge N M → GroupQ) → ℝ}

/-- Changing a representative of a physical kernel leaves the full density unchanged a.e. -/
theorem density_congr_ae (h : 2 ≤ T)
    (e : Function.uncurry K =ᵐ[(planeLaw N M).prod (planeLaw N M)] Function.uncurry J) :
    density (T := T) K =ᵐ[product probability (Edge N M T)] density J := by
  have f (t : ZMod T) : ∀ᵐ U ∂product probability (Edge N M T),
      K (plane U t) (back U t) = J (plane U t) (back U t) :=
    (pair_law t h).quasiMeasurePreserving.ae e
  filter_upwards [ae_all_iff.mpr f] with U u
  exact prod_congr rfl fun t _ => congrArg ENNReal.ofReal (u t)

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
