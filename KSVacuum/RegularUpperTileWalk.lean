import KSVacuum.RegularUpperTileInterior

/-!
# Locality of signed transport, connectors and the full detour
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {U V : Field} {v : Place} {i : Fin 3} {x y d : ℤ}
  (e : Same a b c U V)
include e

theorem Same.segment (p : Inside a b c v) {r : ℕ}
    (q : Inside a b c (shiftAt v i r)) :
    Rect.segment U v i r = Rect.segment V v i r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have a₀ := p.between q (Nat.cast_nonneg r) (by omega)
    have b₀ : Inside a b c (shiftAt v i r + step i) := by
      rw [← shift_one,shift_sum,← Nat.cast_succ]
      exact q
    rw [segment_tail,segment_tail,ih a₀,e _ _ a₀ b₀]

theorem Same.walk (p : Inside a b c v) (q : Inside a b c (shiftAt v i d)) :
    Rect.walk U v i d = Rect.walk V v i d := by
  rcases le_total 0 d with w|w
  · have f : d = (d.toNat:ℤ) := by omega
    rw [f,walk_nat,walk_nat]
    exact e.segment p (by rw [← f]; exact q)
  have f : d = -((-d).toNat:ℤ) := by omega
  rw [f,walk_negative,walk_negative,← f]
  refine congrArg Inv.inv (e.segment q ?_)
  rw [shift_sum,show d+((-d).toNat:ℤ) = 0 by omega,shift_zero]
  exact p

theorem Same.connector (p : Inside a b c v) (q : Inside a b c (shiftAt v 0 x))
    (r : Inside a b c (offsetAt v x y)) :
    Rect.connector U v x y = Rect.connector V v x y :=
  congrArg₂ (· * ·) (e.walk p q) (e.walk q r)

theorem Same.detour (p : Inside a b c v) (q : Inside a b c (shiftAt v 0 x))
    (r : Inside a b c (offsetAt v x y)) (p' : Inside a b c (shiftAt v i d))
    (q' : Inside a b c (shiftAt (shiftAt v i d) 0 x))
    (r' : Inside a b c (offsetAt (shiftAt v i d) x y)) :
    Rect.detour U v i x y d = Rect.detour V v i x y d := by
  rw [Rect.detour,Rect.detour,e.connector p q r,e.connector p' q' r']
  rw [offset_shift] at r'
  rw [e.walk r r']

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
