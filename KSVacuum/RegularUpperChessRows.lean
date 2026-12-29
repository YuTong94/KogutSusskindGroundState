import KSVacuum.RegularUpperChessArray
import KSVacuum.CoverKernelReflectEqual

/-!
# Product marks on each transverse layer and their reflections
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

variable {I J H : Type} {m : ℕ}

variable [Fintype I] [Fintype J] [Fintype H]
  (x : I → ZMod N) (y : J → ZMod M) (t : H → ZMod T)

def rowX (F : J → H → Tile a b c → ℝ) (z : Strip M T a) :=
  ∏ j, ∏ k, F j k (fromX (y j) (t k) z)

def rowY (F : I → H → Tile a b c → ℝ) (z : Strip T N b) :=
  ∏ i, ∏ k, F i k (fromY (x i) (t k) z)

def rowT (F : I → J → Tile a b c → ℝ) (z : Strip N M c) :=
  ∏ i, ∏ j, F i j (fromT (x i) (y j) z)

theorem rowX_bounded {F : J → H → Tile a b c → ℝ} (h : ∀ j k, BoundedMark (F j k)) :
    BoundedMark (rowX y t F) :=
  BoundedMark.product fun j => BoundedMark.product fun k =>
    (h j k).comp (fromX_measurable (y j) (t k))

theorem rowY_bounded {F : I → H → Tile a b c → ℝ} (h : ∀ i k, BoundedMark (F i k)) :
    BoundedMark (rowY x t F) :=
  BoundedMark.product fun i => BoundedMark.product fun k =>
    (h i k).comp (fromY_measurable (x i) (t k))

theorem rowT_bounded {F : I → J → Tile a b c → ℝ} (h : ∀ i j, BoundedMark (F i j)) :
    BoundedMark (rowT x y F) :=
  BoundedMark.product fun i => BoundedMark.product fun j =>
    (h i j).comp (fromT_measurable (x i) (y j))

theorem rowX_alt (F : J → H → Tile a b c → ℝ) :
    alternate (rowX y t F) = fun i : ZMod (2*m) => rowX y t (repeatX F i) := by
  funext i
  unfold alternate repeatX turnX
  split <;> rfl

theorem rowY_alt (F : I → H → Tile a b c → ℝ) :
    alternate (rowY x t F) =
      fun j : ZMod (2*m) => rowY x t (fun i => repeatY F i j) := by
  funext j
  unfold alternate repeatY turnY
  split <;> rfl

theorem rowT_alt (F : I → J → Tile a b c → ℝ) :
    alternate (rowT x y F) =
      fun k : ZMod (2*m) => rowT x y (fun i j => repeatT F i j k) := by
  funext k
  unfold alternate repeatT turnT
  split <;> rfl

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
