import KSVacuum.RegularUpperTileEvaluate
import KSVacuum.RegularUpperTileUniform

/-!
# Application of a straight block to a scaled tile frame
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

def scaled (m j : ℕ) (x y t : ℤ) (r s u : Bool) :=
  Coordinates.window (wide m j) (wide m j) (wide m j)
    (x*(m:ℤ)^j) (y*(m:ℤ)^j) (t*(m:ℤ)^j) r s u

theorem scaled_zero (m : ℕ) (x y t : ℤ) (r s u : Bool) :
    scaled m 0 x y t r s u = Coordinates.window 7 7 7 x y t r s u := by
  simp only [scaled,pow_zero,mul_one]
  rfl

namespace Program

variable [NeZero n] [NeZero l] {d : ℕ} [NeZero d]

theorem scale_step (Q : Mesh k N M T n d l) (hm : 0 < m) (e : k = m)
    (X : ∀ i : ℤ, Q.east.axis.t i = i*m)
    (Y : ∀ i : ℤ, Q.north.axis.t i = i*m)
    (Z : ∀ i : ℤ, Q.time.axis.t i = i*m)
    (j : ℕ) (x y t : ℤ) (r s u : Bool) (U : Edge N M T → GroupQ) :
    Same (wide m j) (wide m j) (wide m j)
      ((step (straightZoom (wide_step hm j)) hm).run
        (((scaled m (j+1) x y t r s u).view N M T).lift U))
      (((scaled m j x y t r s u).view n d l).lift (Q.block U)) := by
  simp only [scaled,pow_succ,← mul_assoc]
  apply step_physical Q _ hm _ _ e
  · exact Knots.straight (wide_step hm j) X (x*(m:ℤ)^j) r
  · exact Knots.straight (wide_step hm j) Y (y*(m:ℤ)^j) s
  exact Knots.straight (wide_step hm j) Z (t*(m:ℤ)^j) u

end Program

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
