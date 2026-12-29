import KSVacuum.RegularUpperTileScale
import KSVacuum.VarianceSymmetryHistoryRun

/-!
# The straight part of a physical grid history is computed on a finite tile
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {X Y d i j b : ℕ} [NeZero X] [NeZero Y] {ζ D β : ℝ}
  {t : GridRun X Y ζ D β d}

/-- Only the integer knot functions are needed, even when the grid
carries additional response, norm and ellipticity data. -/
def Straight (t : GridRun X Y ζ D β d) (m i b : ℕ) :=
  ∀ h, ∀ a : h < d, i ≤ h → h < b →
    (t.move h a).k = m ∧
    (∀ v : ℤ, (t.move h a).P.east.axis.t v = v*m) ∧
    (∀ v : ℤ, (t.move h a).P.north.axis.t v = v*m) ∧
    (∀ v : ℤ, (t.move h a).P.time.axis.t v = v*m)

namespace Program

theorem uniform_physical (hm : 0 < m) (hi : i ≤ d) (hb : b ≤ d)
    (len : i+j = b) (h : Straight t m i b)
    (x y z : ℤ) (r s u : Bool) (U : (t.level 0).Links) :
    Same 7 7 7 ((uniform hm j).run
      (((scaled m j x y z r s u).view (t.level i).N (t.level i).M (t.level i).T).lift
        (t.historyField i hi U)))
      (((Coordinates.window 7 7 7 x y z r s u).view (t.level b).N (t.level b).M
        (t.level b).T).lift (t.historyField b hb U)) := by
  induction j generalizing i with
  | zero =>
    rw [scaled_zero]
    rw [Nat.add_zero] at len
    subst i
    exact Same.refl _
  | succ j ih =>
    have a : i < d := by omega
    obtain ⟨e,p,q,w⟩ := h i a le_rfl (by omega)
    have step₀ := scale_step (t.move i a).P hm e p q w j x y z r s u
      (t.historyField i hi U)
    have h' : Straight t m (i+1) b :=
      fun k l g => h k l (le_trans (Nat.le_succ _) g)
    exact ((uniform hm j).congr step₀).trans (ih a (by omega) h')

end Program

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
