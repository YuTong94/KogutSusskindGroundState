import KSVacuum.RegularUpperChessFamilies
import KSVacuum.CoverKernelReflectSparse

/-!
# Shortening an actual marked Cartesian array, one period at a time
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro
namespace MicroSlice.Tile

variable {a b c N M T : ℕ}

namespace Family

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  {N' M' T' m n l : ℕ} [NeZero N] [NeZero M] [NeZero T]
  [NeZero N'] [NeZero M'] [NeZero T'] [NeZero m] [NeZero n] [NeZero l]
  (X : Family I N a) (Y : Family J M b) (S : Family H T c)
  (A : Shorter N N' a m) (B : Shorter M M' b n) (C : Shorter T T' c l)
  {d s : ℝ} (p : 0 < d) (q : 0 < s) (h : 36*(d*s) ≤ 1)

variable {f : Tile a b c → ℝ} (e : BoundedMark f)
include p q h e

theorem shrinkX :
    value X Y S d s f ≤
      value (copies A.cut) Y S d s f ^ ((Fintype.card I:ℝ)/((2*m:ℕ):ℝ)) *
        Z N M T d s ^ (1 - (Fintype.card I:ℝ)/((N:ℝ)/(a+1))) := by
  have g := A.cut.east_slot p q h A.fits X.disjoint X.facing
    (rowX Y.start S.start (acrossX Y.facing S.facing f))
    (rowX_bounded _ _ (acrossX_bounded _ _ e))
  rw [slotX,nextX] at g
  exact g

theorem shrinkY :
    value X Y S d s f ≤
      value X (copies B.cut) S d s f ^ ((Fintype.card J:ℝ)/((2*n:ℕ):ℝ)) *
        Z N M T d s ^ (1 - (Fintype.card J:ℝ)/((M:ℝ)/(b+1))) := by
  have g := B.cut.north_slot p q h B.fits Y.disjoint Y.facing
    (rowY X.start S.start (acrossY X.facing S.facing f))
    (rowY_bounded _ _ (acrossY_bounded _ _ e))
  rw [slotY,nextY] at g
  exact g

theorem shrinkT :
    value X Y S d s f ≤
      value X Y (copies C.cut) d s f ^ ((Fintype.card H:ℝ)/((2*l:ℕ):ℝ)) *
        Z N M T d s ^ (1 - (Fintype.card H:ℝ)/((T:ℝ)/(c+1))) := by
  have g := C.cut.time_slot p q h C.fits S.disjoint S.facing
    (rowT X.start Y.start (acrossT X.facing Y.facing f))
    (rowT_bounded _ _ (acrossT_bounded _ _ e))
  rw [slotT,nextT] at g
  exact g

end Family
end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
