import KSVacuum.RegularUpperTileAlternate
import KSVacuum.RegularUpperTileMany

/-!
# Repeated microscopic marks force distinct terminal plaquette failures
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {X Y d i j : ℕ} [NeZero X] [NeZero Y] {ζ R β : ℝ}
  {t : GridRun X Y ζ R β d}
variable {r s l₀ : ℕ}

def frame (A B C : ℕ) (v : Board r s l₀) :=
  Coordinates.window A B C (High A v.1) (High B v.2.1) (High C v.2.2)
    (sign v.1) (sign v.2.1) (sign v.2.2)

/-- The local operator agrees with the physical terminal links in each
of the reflected boxes, up to the orientation of the signed frame. -/
def Tiled (t : GridRun X Y ζ R β d) (P : Program A B C 7 7 7) (r s l₀ : ℕ) :=
  ∀ (v : Board r s l₀) (U : (t.level 0).Links),
    Same 7 7 7 (P.run
      (((frame A B C v).view (t.level 0).N (t.level 0).M (t.level 0).T).lift U))
      (((frame 7 7 7 v).view (t.level d).N (t.level d).M (t.level d).T).lift
        (t.historyField d le_rfl U))

namespace Tiled

theorem zero {t : GridRun X Y ζ R β 0} :
    Tiled t (Program.identity 7 7 7) r s l₀ := fun _ _ => Same.refl _

theorem next {t : GridRun X Y ζ R β (j+1)} (g : Schedule t m n)
    (hm : 0 < m) (hn : 0 < n) {x : Cuts n A (wide m j)} {y : Cuts n B (wide m j)}
    (p : C+1 = (wide m j+1)*n)
    (ax : Alternates r x (t.move 0 (by omega)).P.east.axis.t)
    (ay : Alternates s y (t.move 0 (by omega)).P.north.axis.t) :
    Tiled t (Program.initial hm hn ⟨x,y,Cuts.straight p⟩) r s l₀ := by
  intro v U
  exact Program.initial_physical (j := j) hm hn ⟨x,y,Cuts.straight p⟩
    le_rfl (g.first (by omega)) g.straight (frame A B C v)
    (Low v.1) (Low v.2.1) (Low v.2.2) (sign v.1) (sign v.2.1) (sign v.2.2)
    (ax v.1) (ay v.2.1) (Alternates.clock l₀ hm p (g.clock (by omega)) v.2.2) U

variable [NeZero r] [NeZero s] [NeZero l₀] {ρ z : ℝ}

theorem many {P : Program A B C 7 7 7} (h : Tiled t P r s l₀)
    (ax : (t.level 0).N = 2*r*(A+1)) (ay : (t.level 0).M = 2*s*(B+1))
    (az : (t.level 0).T = 2*l₀*(C+1)) (x : (t.level d).N = 2*r*8)
    (y : (t.level d).M = 2*s*8) (z₀ : (t.level d).T = 2*l₀*8)
    (U : (t.level 0).Links) (e : U ∈ repeatedEvent (Cut.uniform 0 ax)
      (Cut.uniform 0 ay) (Cut.uniform 0 az) (P.bad (threshold ρ z))) :
    (t.level d).many ρ z (t.historyField d le_rfl U) := by
  refine many_of_hits _ (Cut.uniform 0 x) (Cut.uniform 0 y) (Cut.uniform 0 z₀) x y z₀ _ ?_
  intro v
  have f := (repeated_iff _ _ _ _ _).mp e v
  rw [high_point,high_point,high_point] at f
  rw [low_point,low_point,low_point,← front_iff]
  exact (P.test _ (h v U)).mp f

end Tiled

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
