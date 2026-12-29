import KSVacuum.CoverKernelReflectIntegrals

/-!
# The physical torus integral as a cycle of arbitrary marked strips
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {K : Layer N M → Layer N M → ℝ}

def markedMass (K : Layer N M → Layer N M → ℝ) (G : (Edge N M T → GroupQ) → ℝ) :=
  ∫ U, G U * torus K U ∂product probability (Edge N M T)

namespace Cut

variable {J : ℕ} [NeZero J] {W : ZMod J → ℕ} (D : Cut T J W)
  (F : ∀ i, Strip N M (W i) → ℝ)

def test (U : Edge N M T → GroupQ) := ∏ i, F i (D.localStrip i U)

theorem test_bounded (h : ∀ i, BoundedMark (F i)) : BoundedMark (D.test F) := by
  have b := (observe_bounded F h).comp D.data_law.measurable
  simp only [observe,pane_data] at b
  exact b

theorem marked_cycle (p : Mark K) (h : ∀ i, BoundedMark (F i)) :
    markedMass K (D.test F) = cycle (planeLaw N M) J (fun i => stripKernel K (F i)) := by
  let L (i) (z : Strip N M (W i)) := F i z * stripDensity K z
  have a (i) : BoundedMark (L i) := (h i).mul (strip_bounded p)
  have e := integral_map (μ := product probability (Edge N M T))
    (D.data_law (N := N) (M := M)).measurable.aemeasurable
    (observe_bounded L a).measurable.aestronglyMeasurable
  rw [D.data_law.map_eq] at e
  refine Eq.trans ?_ (observe_cycle L a)
  refine Eq.trans ?_ e.symm
  apply integral_congr_ae
  filter_upwards with U
  simp only [observe,L,pane_data,prod_mul_distrib,strip_product,test]

end Cut

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
