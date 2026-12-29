import KSVacuum.RegularUpperChessGeometry
import KSVacuum.CoverKernelReflectUniform

/-!
# The multiple-of-four shortened period and its endpoint loss
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile
namespace Quarter
variable {N w : ℕ}

def count (N w : ℕ) := 2*(N/(4*(w+1)))
def span (N w : ℕ) := 2*count N w*(w+1)

theorem span_eq (N w : ℕ) :
    span N w = 4*(w+1)*(N/(4*(w+1))) := by
  unfold span count
  ring

theorem span_le (N w : ℕ) : span N w ≤ N := by
  rw [span_eq]
  exact Nat.mul_div_le _ _

theorem loss (N w : ℕ) : N < span N w + 4*(w+1) := by
  rw [span_eq]
  have a := Nat.div_add_mod N (4*(w+1))
  have b := Nat.mod_lt N (by omega : 0 < 4*(w+1))
  omega

theorem multiple (N w : ℕ) : 32 ∣ 8*(2*count N w) := by
  unfold count
  exact ⟨N/(4*(w+1)),by ring⟩

variable (p : 4*(w+1) ≤ N)
include p

theorem positive : 0 < count N w :=
  Nat.mul_pos (by decide) (Nat.div_pos p (by omega))

theorem lower : 4*(w+1) ≤ span N w := by
  rw [span_eq]
  exact Nat.le_mul_of_pos_right _ (Nat.div_pos p (by omega))

theorem half : N ≤ 2*span N w := by
  have := loss N w
  have := lower p
  omega

def cut (p : 4*(w+1) ≤ N) (x : ZMod (span N w)) : Shorter N (span N w) w (count N w) :=
  letI : NeZero (count N w) := ⟨(positive p).ne'⟩
  letI : NeZero (span N w) := ⟨(lt_of_lt_of_le (by omega) (lower p)).ne'⟩
  ⟨Cut.uniform x rfl,span_le N w,half p⟩

end Quarter
end MicroSlice.Tile

end KSVacuum.Haar.Forest.Rect.Mesh
