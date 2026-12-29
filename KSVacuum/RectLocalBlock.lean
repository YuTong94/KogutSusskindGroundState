import KSVacuum.RectLocalTransport

/-!
# The whole block map has finite range, even on its singular branch
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable {G : Type} [Group G] {U W : Edge N M T → G} {a b d : ℤ}

theorem Agree.detour_eq (h : Agree x r U W) (u : a.natAbs + b.natAbs + d.natAbs ≤ r) :
    detour U x i a b d = detour W x i a b d := by
  rw [detour,detour,h.connect_eq (a := a) (b := b) (by omega),
    (h.move (near_offset a b) u).walk_eq i (d := d) le_rfl,
    (h.move (near_shift i d) (R := a.natAbs+b.natAbs) (by omega)).connect_eq le_rfl]

theorem Mesh.word_local (h : Agree (P.anchor v) (3*k+1) U W) (u : a.natAbs < k)
    (q : b.natAbs < k) : P.word U a b v p = P.word W a b v p := by
  apply h.detour_eq
  have := P.travel_max v p
  omega

namespace Mesh
variable {U W : Edge N M T → GroupQ}

theorem block_local (h : Agree (P.anchor v) (3*k+1) U W) :
    P.block U (v,i) = P.block W (v,i) := by
  have a := P.east.large
  have q : (0:ℤ).natAbs < k := by omega
  have b : P.raw U v (i,false) = P.raw W v (i,false) := by
    apply congrArg avg
    funext z
    exact congrArg reprQ (P.word_local v _ h (shift_support z.1) (shift_support z.2))
  simp only [block,blockOut,b,P.word_local v (i,false) h q q]

theorem block_around (h : Agree (P.anchor v) ((k+1)*t + (3*k+1)) U W)
    [NeZero n] [NeZero m] [NeZero l] :
    Agree v t (P.block U) (P.block W) :=
  fun e a => P.block_local e.2 e.1 (h.move (P.expand_near a) le_rfl)

end Mesh

end KSVacuum.Haar.Forest.Rect
