import KSVacuum.RectFlatGap

/-!
# Lifted coordinate tree loops, gauge covariance and the cutoff logarithm
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas
variable {k n m l r N M T : ℕ}
  (U : Edge N M T → GroupQ) (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)

def loop :=
  ordered x z U * U (arrive x z,i) * (ordered x (advanceAt i z 1) U)⁻¹

theorem ordered_frame (H : Vert N M T → GroupQ) :
    ordered x z (changeFrame U H) = (H x)⁻¹ * ordered x z U * H (arrive x z) := by
  simp [ordered,connector_gauge,walk_gauge,arrive,mul_assoc]

theorem loop_frame (H : Vert N M T → GroupQ) :
    loop (changeFrame U H) x z i = (H x)⁻¹ * loop U x z i * H x := by
  simp [loop,ordered_frame,changeFrame,tip,arrive_advance,mul_assoc]

def TreeEdge (z : Fin 3 → ℤ) (i : Fin 3) := ∀ j, i < j → z j = 0

theorem tree_factor (h : TreeEdge z i) :
    ordered x z U * U (arrive x z,i) = ordered x (advanceAt i z 1) U := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · simp [ordered,arrive,offsetAt,connector,advanceAt,h 1 (by decide),h 2 (by decide),walk_succ]
  · simp [ordered,arrive,offsetAt,connector,advanceAt,h 2 (by decide),walk_succ,mul_assoc]
  simp [ordered,arrive,offsetAt,connector,advanceAt,walk_succ,mul_assoc]

theorem loop_trivial (h : TreeEdge z i) : loop U x z i = 1 := by
  rw [loop,tree_factor _ _ _ _ h,mul_inv_cancel]

variable (V : Edge N M T → GroupQ)

def chi := angle (loop V x z i)

theorem zero_tree (h : TreeEdge z i) : chi x z i V = 0 := by
  rw [chi,loop_trivial _ _ _ _ h,angle_one]

end KSVacuum.Haar.Forest.Rect.TreeChart
