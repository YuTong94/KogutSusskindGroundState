import KSVacuum.CoverKernelReflectPanes
import KSVacuum.CoverKernelReflectStripKernel

/-!
# Exact marked word after integrating independent interiors
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Cut

variable {N M J : ℕ} [NeZero J] {W : ZMod J → ℕ}
  (F : ∀ i, Strip N M (W i) → ℝ) (h : ∀ i, BoundedMark (F i))

def observe (z : Data N M W) := ∏ i, F i (pane z i)

include h in
theorem observe_bounded : BoundedMark (observe F) :=
  BoundedMark.product (F := fun i z => F i (pane z i)) fun i =>
    (h i).comp (pane_measurable i)

variable [NeZero N] [NeZero M]

abbrev grids (N M : ℕ) [NeZero N] [NeZero M] (W : ZMod J → ℕ) :=
  (tupleLaw W (planeLaw N M)).prod (tupleLaw (fun i => W i+1) (normalLaw N M))

theorem observe_fiber (A : ZMod J → Layer N M) (x : Tuples W (Layer N M)) :
    (∫ g, observe F (A,x,g) ∂tupleLaw (fun i => W i+1) (normalLaw N M)) =
      ∏ i, ∫ g, F i (withEnds (A i) (A (i+1)) (x i),g) ∂rowLaw (normalLaw N M) (W i+1) :=
  integral_fintype_prod_eq_prod (E := fun i => Fin (W i+1) → Frames N M)
    (fun i g => F i (withEnds (A i) (A (i+1)) (x i),g))
    (μ := fun i => rowLaw (normalLaw N M) (W i+1))

include h in
theorem observe_cycle :
    (∫ z, observe F z ∂(periodicLaw (planeLaw N M) J).prod (grids N M W)) =
      cycle (planeLaw N M) J (fun i => stripIntegral (F i)) := by
  have a := observe_bounded F h
  rw [integral_prod _ (a.integrable ((periodicLaw (planeLaw N M) J).prod (grids N M W)))]
  apply integral_congr_ae
  filter_upwards with A
  have b : BoundedMark (fun z => observe F (A,z)) :=
    a.comp (measurable_const.prodMk measurable_id)
  unfold grids
  rw [integral_prod _ (b.integrable (grids N M W))]
  simp_rw [observe_fiber]
  exact integral_fintype_prod_eq_prod (E := fun i => Fin (W i) → Layer N M)
    (fun i x => ∫ g, F i (withEnds (A i) (A (i+1)) x,g) ∂rowLaw (normalLaw N M) (W i+1))
    (μ := fun i => rowLaw (planeLaw N M) (W i))

end Cut

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
