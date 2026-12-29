import KSVacuum.RegularUpperTileFill
import KSVacuum.RegularUpperChessPhysical

/-!
# Composition of independent closed-tile orientations and repeated readings
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

theorem orient_measurable (r s u : Bool) : Measurable (@orient a b c r s u) :=
  (orientX_measurable r).comp ((orientY_measurable s).comp (orientT_measurable u))

theorem inverse_twice (r s : Bool) (g : GroupQ) :
    inverseIf r (inverseIf s g) = inverseIf (r ^^ s) g := by
  cases r <;> cases s <;> simp [inverseIf]

theorem turn_twice (r s : Bool) (i : Fin a) :
    turn r (turn s i) = turn (r ^^ s) i := by
  cases r <;> cases s <;> simp [turn]

theorem orient_twice (r s u x y z : Bool) (V : Tile a b c) :
    orient r s u (orient x y z V) = orient (x ^^ r) (y ^^ s) (z ^^ u) V := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i j k
  · rw [orient_east,orient_east,orient_east,turn_twice,turn_twice,turn_twice,
      inverse_twice,Bool.xor_comm r]
  · rw [orient_north,orient_north,orient_north,turn_twice,turn_twice,turn_twice,
      inverse_twice,Bool.xor_comm s]
  rw [orient_time,orient_time,orient_time,turn_twice,turn_twice,turn_twice,
    inverse_twice,Bool.xor_comm u]

theorem mem_copies (D : Set (Tile a b c)) (i : Board m n l) (V : Tile a b c) :
    V ∈ copies D i ↔ orient (sign i.1) (sign i.2.1) (sign i.2.2) V ∈ D := by
  rw [orient,orientX_sign,orientY_sign,orientT_sign]
  rfl

variable (X : Cut N (2*m) (fun _ => a)) (Y : Cut M (2*n) (fun _ => b))
  (S : Cut T (2*l) (fun _ => c))

theorem repeated_iff (D : Set (Tile a b c)) (U : Edge N M T → GroupQ) :
    U ∈ repeatedEvent X Y S D ↔ ∀ i : Board m n l,
      orient (sign i.1) (sign i.2.1) (sign i.2.2)
        (read (X.point i.1) (Y.point i.2.1) (S.point i.2.2) U) ∈ D :=
  forall_congr' fun i => mem_copies D i _

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
