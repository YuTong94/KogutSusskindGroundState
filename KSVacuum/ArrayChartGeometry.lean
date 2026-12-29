import KSVacuum.ArrayChartProduct

/-!
# The product charts are homeomorphisms between open sets
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)

omit [Fintype I] in
theorem put_cont : Continuous (put g) := continuous_pi fun i =>
  (continuous_rotate.comp (continuous_apply i)).mul continuous_const

omit [Fintype I] in
theorem read_cont : Continuous (read g) := continuous_pi fun i =>
  continuous_angle.comp ((continuous_apply i).mul continuous_const)

omit [Fintype I] in
@[simp] theorem put_zero : put g 0 = g := by funext i; simp [put]

omit [Fintype I] in
@[simp] theorem read_same : read g g = 0 := by funext i; simp [read]

omit [Fintype I] in
theorem mem_coords : x ∈ coords d I ↔ ∀ i, ‖x i‖ < d := by simp [coords]

omit [Fintype I] in
theorem mem_region : u ∈ region d g ↔ ∀ i, u i * (g i)⁻¹ ∈ patch d := by simp [region,linkPatch]

omit [Fintype I] in
theorem read_mem (hu : u ∈ region d g) : read g u ∈ coords d I :=
  (mem_coords _).mpr fun i => ((mem_region _ _).mp hu i).2

omit [Fintype I] in
theorem put_read (hu : u ∈ region d g) : put g (read g u) = u := by
  funext i
  rw [put,read,rotate_angle ((mem_region g u).mp hu i).1,inv_mul_cancel_right]

include h

omit [Fintype I] in
theorem zero_mem : 0 ∈ coords d I := (mem_coords _).mpr fun _ => by simpa using h.pos

omit [Fintype I] in
theorem put_mem (hx : x ∈ coords d I) : put g x ∈ region d g := by
  apply (mem_region _ _).mpr
  intro i
  rw [put,mul_inv_cancel_right]
  exact h.mem_patch ((mem_coords x).mp hx i)

omit [Fintype I] in
theorem read_put (hx : x ∈ coords d I) : read g (put g x) = x := by
  funext i
  rw [read,put,mul_inv_cancel_right,h.inverse _ ((mem_coords x).mp hx i)]

def chart (h : LinkBox d) (g : I → SU2) : OpenPartialHomeomorph (I → Color) (I → SU2) where
  toFun := put g
  invFun := read g
  source := coords d I
  target := region d g
  map_source' _ hx := put_mem h _ _ hx
  map_target' _ hu := read_mem _ _ hu
  left_inv' _ hx := read_put h _ _ hx
  right_inv' _ hu := put_read _ _ hu
  open_source := coords_open _ _
  open_target := region_open _ _
  continuousOn_toFun := (put_cont _).continuousOn
  continuousOn_invFun := (read_cont _).continuousOn

end KSVacuum.Atlas.ArrayChart
