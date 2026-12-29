import KSVacuum.RegularUpperChessArray

/-!
# Cartesian arrays with independent orientations along all three axes
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

variable {I J H : Type} {m : ℕ}

def orientX (r : Bool) := if r then @flipX a b c else id
def orientY (r : Bool) := if r then @flipY a b c else id
def orientT (r : Bool) := if r then @flipT a b c else id

def sign (i : ZMod (2*m)) := if Even i.val then false else true

theorem orientX_sign (i : ZMod (2*m)) :
    @orientX a b c (sign i) = turnX i := by
  unfold sign turnX
  split <;> rfl

theorem orientY_sign (i : ZMod (2*m)) :
    @orientY a b c (sign i) = turnY i := by
  unfold sign turnY
  split <;> rfl

theorem orientT_sign (i : ZMod (2*m)) :
    @orientT a b c (sign i) = turnT i := by
  unfold sign turnT
  split <;> rfl

theorem orientX_measurable (r : Bool) : Measurable (@orientX a b c r) := by
  cases r
  · exact measurable_id
  exact flipX_measurable

theorem orientY_measurable (r : Bool) : Measurable (@orientY a b c r) := by
  cases r
  · exact measurable_id
  exact flipY_measurable

theorem orientT_measurable (r : Bool) : Measurable (@orientT a b c r) := by
  cases r
  · exact measurable_id
  exact flipT_measurable

theorem orientXY (r s : Bool) (A : Tile a b c) :
    orientX r (orientY s A) = orientY s (orientX r A) := by cases r <;> cases s <;> rfl

theorem orientXT (r s : Bool) (A : Tile a b c) :
    orientX r (orientT s A) = orientT s (orientX r A) := by cases r <;> cases s <;> rfl

theorem orientYT (r s : Bool) (A : Tile a b c) :
    orientY r (orientT s A) = orientT s (orientY r A) := by cases r <;> cases s <;> rfl

variable (r : I → Bool) (s : J → Bool) (u : H → Bool) {f : Tile a b c → ℝ}

def oriented (f : Tile a b c → ℝ) : Marks I J H a b c :=
  fun i j k => f ∘ orientX (r i) ∘ orientY (s j) ∘ orientT (u k)

theorem oriented_good (h : BoundedMark f) : Good (oriented r s u f) :=
  fun i j k => ((h.comp (orientX_measurable (r i))).comp
    (orientY_measurable (s j))).comp (orientT_measurable (u k))

variable {n l : ℕ}

theorem oriented_replica (f : Tile a b c → ℝ) :
    oriented sign sign sign f = replica (m := m) (n := n) (l := l) f := by
  funext i j k
  rw [oriented,replica,orientX_sign,orientY_sign,orientT_sign]

end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
