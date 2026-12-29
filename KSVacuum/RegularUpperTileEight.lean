import KSVacuum.RegularUpperTileSigns
import KSVacuum.RegularUpperTilePiece
import KSVacuum.RegularUpperTilePack

/-!
# The product of eight alternating failures is invariant under each block reflection
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

theorem inner_half (a : ℕ) (i x : Bool) :
    innerOffset (doubled a) a (halfOffset a i) x = halfOffset a (x ^^ i) := by
  cases x <;> cases i <;> simp [innerOffset,doubled,halfOffset] <;> omega

theorem piece_congr {r s t u v w : ℕ} (p : r+a ≤ A) (q : s+b ≤ B) (h : t+c ≤ C)
    (f : u+a ≤ A) (g : v+b ≤ B) (l : w+c ≤ C) (x : r = u) (y : s = v) (z : t = w) :
    piece p q h = piece f g l := by
  subst u v w
  rfl

def eighth (i j k : Bool) : Tile (doubled a) (doubled b) (doubled c) → Tile a b c :=
  piece (half_fit a i) (half_fit b j) (half_fit c k)

theorem eighth_orient (i j k x y z : Bool) (V : Tile (doubled a) (doubled b) (doubled c)) :
    eighth i j k (orient x y z V) =
      orient x y z (eighth (x ^^ i) (y ^^ j) (z ^^ k) V) := by
  rw [eighth,piece_orient,eighth]
  exact congrArg (fun f => orient x y z (f V))
    (piece_congr _ _ _ _ _ _ (inner_half ..) (inner_half ..) (inner_half ..))

variable (D : Set (Tile a b c)) (r s t : Bool)

def eight : Set (Tile (doubled a) (doubled b) (doubled c)) :=
  {V | ∀ i j k : Bool, orient (i ^^ r) (j ^^ s) (k ^^ t) (eighth i j k V) ∈ D}

theorem eight_measurable (h : MeasurableSet D) : MeasurableSet (eight D r s t) := by
  simp only [eight,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun k => h.preimage
      ((orient_measurable (i ^^ r) (j ^^ s) (k ^^ t)).comp
        (piece_measurable (half_fit a i) (half_fit b j) (half_fit c k)))

theorem eight_orient (x y z : Bool) (V : Tile (doubled a) (doubled b) (doubled c)) :
    orient x y z V ∈ eight D r s t ↔ V ∈ eight D r s t := by
  constructor
  · intro h i j k
    have e := h (x ^^ i) (y ^^ j) (z ^^ k)
    simpa only [eighth_orient,orient_twice,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor] using e
  intro h i j k
  rw [eighth_orient,orient_twice,← Bool.xor_assoc,← Bool.xor_assoc,← Bool.xor_assoc]
  exact h _ _ _

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
