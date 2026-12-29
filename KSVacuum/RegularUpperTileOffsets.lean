import KSVacuum.RegularUpperTileView

/-!
# The tent law is unchanged under each independent coordinate sign
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

def mirrorDraw (r : Bool) : Equiv.Perm (Draw k) :=
  if r then Equiv.prodComm _ _ else Equiv.refl _

theorem mirrorDraw_shift (r : Bool) (u : Draw k) : shift (mirrorDraw r u) = signed r (shift u) := by
  cases r
  · rfl
  change (u.2.val : ℤ) - u.1.val = -((u.1.val:ℤ) - u.2.val)
  omega

theorem avg_signed {W : Type} [AddCommMonoid W] [Module ℝ W]
    (r s : Bool) (f : ℤ → ℤ → W) :
    avg (fun z : Sample k => f (signed r (shift z.1)) (signed s (shift z.2))) =
      avg (fun z : Sample k => f (shift z.1) (shift z.2)) := by
  unfold avg
  rw [← ((mirrorDraw r).prodCongr (mirrorDraw s)).sum_comp (fun z : Sample k => f (shift z.1) (shift z.2))]
  simp only [← mirrorDraw_shift]
  rfl

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
