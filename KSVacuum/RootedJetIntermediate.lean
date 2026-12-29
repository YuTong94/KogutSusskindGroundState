import KSVacuum.RootedJetFrameError
import KSVacuum.RootedJetThen

/-!
# Reconstruction is the exact finite sum of the intermediate matrix entries
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow hiding tip
variable {n m l R d : ℕ} [NeZero n] [NeZero m] [NeZero l]
  (v : Energy.Lattice) (A : Edge n m l → ℍ) (x : Vert n m l) (e : Edge n m l)
  (i j : Fin 3) (a : Index) (s : Linearized.Skew A) (fit : FitsWindow n m l R)
variable {N M T k : ℕ} (w : Energy.Lattice) (b : Series.Slot)
  (L : (Edge n m l → Color) →ₗ[ℝ] (Edge N M T → ℍ))

omit [NeZero n] [NeZero m] [NeZero l] in
theorem centre_invariant (h : PreservesGradients L) :
    readSlot N M T w b (L (centredField x A)) = readSlot N M T w b (L (colourField A)) := by
  obtain ⟨ψ,p,g⟩ := h (treeFrame x A) (treeFrame_skew A x)
  rw [centredField,map_sub,map_sub,g,read_gradient_zero p,sub_zero]

omit [NeZero n] [NeZero m] [NeZero l] in
theorem box_outside (q : Series.Slot) (u : q ∉ markedBox v R) :
    boxMatrix L R v w b q = 0 := by
  have d : ¬ Series.distance v q.1 ≤ R := fun z =>
    u (mem_product.mpr ⟨slot_of_distance v R q.1 z,mem_univ _⟩)
  have e : treePick n m l R v q.1 = none := ite_eq_right (fun h => d h.1)
  rw [boxMatrix,boxDirection,e,insert_none,map_zero,map_zero]

omit [NeZero n] [NeZero m] [NeZero l] in
theorem intermediate_sum (R : ℕ) :
    readSlot N M T w b (L (reconstructed v R A)) =
      ∑' a, boxMatrix L R v w b a * readSlot n m l v a A := by
  rw [reconstructed,probe_read,tsum_eq_sum (s := markedBox v R)]
  · exact sum_congr rfl fun _ _ => mul_comm ..
  intro q u
  rw [box_outside v w b L q u,zero_mul]

end KSVacuum.Haar.Forest.Rect.Mesh
