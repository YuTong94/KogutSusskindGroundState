import KSVacuum.RegularUpperTileRead
import KSVacuum.RegularUpperTileReflection
import KSVacuum.RegularUpperTileBlock

/-!
# Measurable compositions of local block maps on arbitrary rectangular tiles
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

/-- The function is defined on the full coordinate cover, but evaluation of
an interior link depends only on the corresponding closed input tile. -/
structure Program (A B C a b c : ℕ) where
  run : Field → Field
  measurable : Measurable run
  congr : ∀ {U V}, Same A B C U V → Same a b c (run U) (run V)

namespace Program

def identity (a b c : ℕ) : Program a b c a b c :=
  ⟨id,measurable_id,fun h => h⟩

def step (P : Zoom k A B C a b c) (p : 0 < k) : Program A B C a b c :=
  ⟨P.block,P.measurable,fun h => P.localize p h⟩

def after (F : Program a b c n m l) (E : Program A B C a b c) :
    Program A B C n m l where
  run := F.run ∘ E.run
  measurable := F.measurable.comp E.measurable
  congr h := F.congr (E.congr h)

variable (F : Program A B C 7 7 7) (θ : ℝ)

def bad : Set (Tile A B C) := (F.run ∘ fill) ⁻¹' fails θ

theorem bad_measurable : MeasurableSet (F.bad θ) :=
  (fails_measurable θ).preimage (F.measurable.comp fill_measurable)

theorem test {x y t X Y Z : ℤ} {r s u : Bool}
    {U : Edge N M T → GroupQ} {V : Edge n m l → GroupQ}
    (h : Same 7 7 7
      (F.run (((Coordinates.window A B C x y t r s u).view N M T).lift U))
      (((Coordinates.window 7 7 7 X Y Z r s u).view n m l).lift V)) :
    orient r s u (read x y t U) ∈ F.bad θ ↔
      ((Coordinates.front X Y Z).view n m l).lift V ∈ fails θ :=
  ((((F.congr (read_lift A B C x y t r s u U)).trans h).fails θ).trans
    (Coordinates.reflected_fails X Y Z r s u V θ))

end Program

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
