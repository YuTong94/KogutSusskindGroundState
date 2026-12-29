import KSVacuum.RegularUpperTileContain
import KSVacuum.RegularUpperTileLine

/-!
# An embedded earlier interval returns to its original shifted tiling
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {i j : ℕ}

theorem wide_dvd (hk : 0 < k) (h : j ≤ i) : wide k j + 1 ∣ wide k i + 1 := by
  rw [wide_eq hk,wide_eq hk]
  exact mul_dvd_mul_left _ (pow_dvd_pow k h)

namespace Line

variable [NeZero N] (D : Line k i N n) (E : Line k j N m)

theorem multiple (h : j ≤ i) (o : Bool) :
    ((4*k^j:ℕ):ZMod N) ∣ (D.upper o).point 0 := by
  have g : 4*k^j ∣ tileOffset o*k^i := by
    exact Nat.mul_dvd_mul (by cases o <;> decide) (pow_dvd_pow k h)
  obtain ⟨w,e⟩ := g
  rw [upper,Cut.uniform_point,ZMod.val_zero,zero_mul,Nat.cast_zero,add_zero,
    offset,e,Nat.cast_mul (4*k^j) w]
  exact dvd_mul_right _ _

theorem earlier (hk : 0 < k) (h : j ≤ i) (o v : Bool) (r : ZMod (2*(2*E.count))) :
    ∃ p : Contain (D.upper o) (wide k j) ((E.upper v).point r),
      ∃ u : ZMod (2*D.count) ↪ ZMod (2*(2*E.count)),
        ∀ l, p.pieces.start l = (E.upper v).point (u l) := by
  have d := wide_dvd hk h
  have b : wide k j ≤ wide k i :=
    Nat.le_of_succ_le_succ (Nat.le_of_dvd (by omega) d)
  obtain ⟨p⟩ := Contain.exists_of_le (D.offset o) ((E.upper v).point r) b D.fine
  refine ⟨p,?_⟩
  exact Contain.embedding (D := D.upper o) (E := E.upper v) (j := r) p
    (by rw [wide_eq hk];ring) d (D.multiple h o) (E.multiple le_rfl v)

end Line

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
