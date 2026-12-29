import KSVacuum.RegularUpperTileLine
import KSVacuum.RegularUpperTileRun
import KSVacuum.RegularUpperTileMany
import KSVacuum.RegularUpperTileSigns

/-!
# The eight possible offsets of a uniform failed-tile event
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {X Y d i j : ℕ} [NeZero X] [NeZero Y] {ζ R β : ℝ}
  {t : GridRun X Y ζ R β d}

structure Layout (t : GridRun X Y ζ R β d) (k i : ℕ) where
  east : Line k i (t.level 0).N (t.level i).N
  north : Line k i (t.level 0).M (t.level i).M
  time : Line k i (t.level 0).T (t.level i).T

abbrev Offset := Bool × Bool × Bool

namespace Layout

variable (W : Layout t k i)

abbrev Idx := Board (2*W.east.count) (2*W.north.count) (2*W.time.count)

def count := Fintype.card W.Idx

theorem count_eq : (W.count:ℝ) = (t.level i).tiles :=
  Local.count_eq _ W.east.coarse W.north.coarse W.time.coarse

theorem count_large : 8 ≤ W.count := by
  simp only [count,Idx,Board,Fintype.card_prod,ZMod.card]
  have x := NeZero.pos W.east.count
  have y := NeZero.pos W.north.count
  have z := NeZero.pos W.time.count
  calc
    8 ≤ 2*(2*1) * (2*(2*1) * (2*(2*1))) := by decide
    _ ≤ _ := by gcongr <;> omega

variable (o : Offset) (v : W.Idx)

def extract (U : (t.level 0).Links) : Tile (wide k i) (wide k i) (wide k i) :=
  read ((W.east.upper o.1).point v.1) ((W.north.upper o.2.1).point v.2.1)
    ((W.time.upper o.2.2).point v.2.2) U

def bad (θ : ℝ) (U : (t.level i).Links) :=
  Hit θ U ((W.east.lower o.1).point v.1) ((W.north.lower o.2.1).point v.2.1)
    ((W.time.lower o.2.2).point v.2.2)

theorem test (hk : 0 < k) (b : i ≤ d) (s : Straight t k 0 i) (θ : ℝ)
    (r u w : Bool) (U : (t.level 0).Links) :
    orient r u w (W.extract o v U) ∈ (Program.uniform hk i).bad θ ↔
      W.bad o v θ (t.historyField i b U) := by
  rw [extract,bad,W.east.upper_point hk,W.north.upper_point hk,W.time.upper_point hk,
    W.east.lower_point,W.north.lower_point,W.time.lower_point,← front_iff]
  exact (Program.uniform hk i).test θ
    (Program.uniform_physical hk (Nat.zero_le d) b (zero_add i) s
      (W.east.start o.1 v.1) (W.north.start o.2.1 v.2.1)
      (W.time.start o.2.2 v.2.2) r u w U)

end Layout

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
