import KSVacuum.RegularUpperChessStrip
import KSVacuum.CoverKernelReflectMarked

/-!
# Cartesian fields of bounded closed-tile marks
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

variable {I J H : Type} {m : ℕ}

abbrev Marks (I J H : Type) (a b c : ℕ) := I → J → H → Tile a b c → ℝ

def Good (F : Marks I J H a b c) := ∀ i j k, BoundedMark (F i j k)

def turnX (i : ZMod (2*m)) := if Even i.val then id else @flipX a b c
def turnY (i : ZMod (2*m)) := if Even i.val then id else @flipY a b c
def turnT (i : ZMod (2*m)) := if Even i.val then id else @flipT a b c

def repeatX (F : J → H → Tile a b c → ℝ) : Marks (ZMod (2*m)) J H a b c :=
  fun i j k => F j k ∘ turnX i

def repeatY (F : I → H → Tile a b c → ℝ) : Marks I (ZMod (2*m)) H a b c :=
  fun i j k => F i k ∘ turnY j

def repeatT (F : I → J → Tile a b c → ℝ) : Marks I J (ZMod (2*m)) a b c :=
  fun i j k => F i j ∘ turnT k

variable {n l : ℕ} {F : Marks I J H a b c}

def replica (f : Tile a b c → ℝ) : Marks (ZMod (2*m)) (ZMod (2*n)) (ZMod (2*l)) a b c :=
  fun i j k => f ∘ turnX i ∘ turnY j ∘ turnT k

theorem Good.repeatX (h : Good F) (i : I) : Good (repeatX (m := m) (F i)) := by
  intro r j k
  unfold Tile.repeatX turnX
  split
  · exact h i j k
  exact (h i j k).comp flipX_measurable

theorem Good.repeatY (h : Good F) (j : J) :
    Good (repeatY (m := m) fun i => F i j) := by
  intro i r k
  unfold Tile.repeatY turnY
  split
  · exact h i j k
  exact (h i j k).comp flipY_measurable

theorem Good.repeatT (h : Good F) (k : H) :
    Good (repeatT (m := m) fun i j => F i j k) := by
  intro i j r
  unfold Tile.repeatT turnT
  split
  · exact h i j k
  exact (h i j k).comp flipT_measurable

variable [Fintype I] [Fintype J] [Fintype H]
  (x : I → ZMod N) (y : J → ZMod M) (t : H → ZMod T)

def array (F : Marks I J H a b c) (U : Edge N M T → GroupQ) :=
  ∏ i, ∏ j, ∏ k, F i j k (read (x i) (y j) (t k) U)

theorem Good.array (h : Good F) : BoundedMark (array x y t F) := by
  unfold Tile.array
  exact BoundedMark.product fun i => BoundedMark.product fun j =>
    BoundedMark.product fun k => (h i j k).comp (read_measurable _ _ _)

variable [NeZero N] [NeZero M] [NeZero T] {K : Layer N M → Layer N M → ℝ}

def mass (K : Layer N M → Layer N M → ℝ) (F : Marks I J H a b c) :=
  markedMass K (array x y t F)

theorem Good.mass_nonneg (h : Good F) (p : ∀ A B, 0 ≤ K A B) : 0 ≤ mass x y t K F :=
  integral_nonneg fun U => mul_nonneg ((h.array x y t).nonneg U) (torus_nonneg p U)

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
