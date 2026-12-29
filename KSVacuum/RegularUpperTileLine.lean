import KSVacuum.RegularUpperTileUniform
import KSVacuum.CoverKernelReflectOffsets

/-!
# One straight coordinate with a multiple of four tiles
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

structure Line (k i N n : ℕ) where
  count : ℕ
  pos : NeZero count
  coarse : n = 2*(2*count)*8
  fine : N = 2*(2*count)*(wide k i+1)

attribute [instance] Line.pos

namespace Line

variable {i : ℕ}

theorem exists_of_count (hk : 0 < k) [NeZero n] (g : 32 ∣ n)
    (h : N = n*k^i) : Nonempty (Line k i N n) := by
  obtain ⟨d,e⟩ := g
  have v : NeZero d := ⟨fun z => NeZero.ne n (by rw [e,z,mul_zero])⟩
  exact ⟨⟨d,v,by rw [e]; ring,by rw [h,e,wide_eq hk]; ring⟩⟩

variable (D : Line k i N n)

def start (o : Bool) (j : ZMod (2*(2*D.count))) : ℤ :=
  (tileOffset o:ℤ) + j.val*8

def offset (_D : Line k i N n) (o : Bool) : ZMod N := ↑(tileOffset o * k^i)

def upper [NeZero N] (o : Bool) : Cut N (2*(2*D.count)) (fun _ => wide k i) :=
  Cut.uniform (D.offset o) D.fine

def lower [NeZero n] (o : Bool) : Cut n (2*(2*D.count)) (fun _ => 7) :=
  Cut.uniform ↑(tileOffset o) D.coarse

theorem lower_point [NeZero n] (o : Bool) (j : ZMod (2*(2*D.count))) :
    (D.lower o).point j = ↑(D.start o j) := by
  simp [lower,Cut.uniform_point,start]

theorem upper_point [NeZero N] (hk : 0 < k) (o : Bool) (j : ZMod (2*(2*D.count))) :
    (D.upper o).point j = ↑(D.start o j * (k:ℤ)^i) := by
  rw [upper,Cut.uniform_point,wide_eq hk]
  simp only [offset,start,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_mul,
    Int.cast_natCast,Int.cast_ofNat,Int.cast_pow,Int.cast_add]
  ring

theorem contains [NeZero n] (x : ZMod n) :
    ∃ (o : Bool) (j : ZMod (2*(2*D.count))) (q : ℕ), 2 ≤ q ∧ q ≤ 5 ∧
      x = (D.lower o).point j + ↑q := tile_interior D.coarse x

end Line

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
