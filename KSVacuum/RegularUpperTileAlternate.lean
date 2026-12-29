import KSVacuum.RegularUpperTileSchedule
import KSVacuum.RegularUpperTileSigns

/-!
# Alternating spatial words and straight time knots in a reflected rectangle
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {i j r : ℕ}

def High (A : ℕ) (v : ZMod (2*r)) : ℤ := v.val*((A:ℤ)+1)

def Low (v : ZMod (2*r)) : ℤ := (v.val:ℤ)*8

def Alternates (r : ℕ) (P : Cuts n A (wide m j)) (f : ℤ → ℤ) :=
  ∀ v : ZMod (2*r), Knots P f (Axis.start (High A v) A (sign v))
    (Axis.start (Low v*(m:ℤ)^j) (wide m j) (sign v))

theorem High.wide_eq (hm : 0 < m) (j : ℕ) (v : ZMod (2*r)) :
    High (wide m j) v = Low v*(m:ℤ)^j := by
  rw [High,Low,wide_cast hm,mul_assoc]

theorem Alternates.words {f : ℤ → ℤ} {P : Cuts n A (wide m j)} (hm : 0 < m)
    (e : ∀ (v : ZMod (2*r)) (s : ℤ), 0 ≤ s → s ≤ (wide m j:ℤ)+1 →
      f (v.val*((wide m j:ℤ)+1)+s) =
        v.val*((A:ℤ)+1) + if Even v.val then P.t s else (A:ℤ)+1-P.t ((wide m j:ℤ)+1-s)) :
    Alternates r P f := by
  intro v
  rw [← High.wide_eq hm]
  exact Knots.alternate P v (e v)

theorem Alternates.clock {f : ℤ → ℤ} (r : ℕ) (hm : 0 < m) (p : C+1 = (wide m j+1)*n)
    (e : ∀ x : ℤ, f x = x*n) : Alternates r (Cuts.straight p) f := by
  intro v
  have d : (C:ℤ)+1 = ((wide m j:ℤ)+1)*n := by exact_mod_cast p
  have h : High C v = Low v*(m:ℤ)^j*n := by
    rw [← High.wide_eq hm,High,High,d,mul_assoc]
  rw [h]
  exact Knots.straight p e _ _

theorem high_point [NeZero N] [NeZero r] (e : N = 2*r*(A+1)) (v : ZMod (2*r)) :
    (Cut.uniform 0 e).point v = (High A v:ZMod N) := by
  simp [High,Cut.uniform_point]

theorem low_point [NeZero N] [NeZero r] (e : N = 2*r*8) (v : ZMod (2*r)) :
    (Cut.uniform (w := 7) 0 e).point v = (Low v:ZMod N) := by
  simp [Low,Cut.uniform_point]

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
