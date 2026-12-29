import KSVacuum.CoarseFrameBandOwner
import KSVacuum.CoarseFrameBandField
import KSVacuum.NeumannPinRange

/-!
# Visible scalar coordinates and their parent-link collars
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

open Atlas
variable {k n m l r R N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh k N M T n m l) (w : Window k)
open Neumann

def marked (r : ℕ) (a : Bool) (i : P.Scalar) : Prop :=
  Around (r/k+6) (center l a) (P.location i).2.2

abbrev rightPins (r : ℕ) := marked P r true
def leftPins (r : ℕ) (i : Neumann.Free (rightPins P r)) : Prop := marked P r false i.val

/-- Collars are measured in parent lattice spacings. -/
structure Room (k T l r R d : ℕ) : Prop where
  child : 20*(r+2) < T
  parent : 20*(R+2) < l
  room : r/k+10+d ≤ R

variable {d : ℕ}

theorem pins_apart (g : Room k T l r R d) {i j : P.Scalar}
    (a : marked P r false i) (b : marked P r true j) :
    4*R < P.scalarGrid.dist i j := by
  have f := g.room
  have h := g.parent
  apply lt_of_not_ge
  intro t
  have x : Around (l/8) (center l false) (P.location i).2.2 := a.mono (by omega)
  have y : Around (l/8) (center l true) (P.location j).2.2 := b.mono (by omega)
  exact FixedStop.apart P.time.even (by omega : 20*R < l) x y ((P.scalar_iff i j).mp t).time

theorem unpinned (g : Room k T l r R d) {i : P.Scalar}
    (a : marked P r false i) : ¬ rightPins P r i := by
  intro b
  have h := pins_apart P g a b
  have q : P.scalarGrid.dist i i ≤ 0 := (P.scalar_iff i i).mpr (.refl _)
  omega

theorem separated (g : Room k T l r R d)
    (i : Pins (leftPins P r)) (j : Pins (rightPins P r)) :
    (d:ℝ) ≤ P.scalarGrid.d i.val.val j.val := by
  have h := pins_apart P g i.property j.property
  have f : d ≤ R := (Nat.le_add_left _ _).trans g.room
  change (d:ℝ) ≤ (P.scalarGrid.dist i.val.val j.val:ℝ)
  exact_mod_cast (by omega : d ≤ P.scalarGrid.dist i.val.val j.val)

theorem pin_agree (g : Room k T l r R d) {a : Bool} {i : P.Scalar}
    {B C : Edge n m l → GroupQ}
    (u : B ∘ read n m l R a = C ∘ read n m l R a) (t : marked P r a i) :
    Agree (P.location i) (d+4) B C := by
  have f := g.room
  exact agree u t (by omega)

theorem pin_near (g : Room k T l r R d) {a : Bool} {i : P.Scalar}
    {B C : Edge n m l → GroupQ}
    (u : B ∘ read n m l R a = C ∘ read n m l R a) (t : marked P r a i) (j : P.Scalar)
    (h : P.scalarGrid.dist i j ≤ d+4) :
    Agree (P.location j) (d+4-P.scalarGrid.dist i j) B C :=
  (pin_agree P g u t).move ((P.scalar_iff i j).mp le_rfl) (by omega)

end KSVacuum.Haar.Forest.Rect.Mesh.Band
