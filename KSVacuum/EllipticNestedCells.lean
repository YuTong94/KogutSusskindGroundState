import KSVacuum.EllipticSplitRows

/-!
# Half-open cells of nested periodic grids compose exactly
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {m p : ℕ} [NeZero m] [NeZero l] {g f : AxisMap k} {u v : AxisMap r}
  {a b : AxisMap p}

def Nested (g : AxisMap k) (u : AxisMap r) (a : AxisMap p) :=
  ∀ j : ℤ, g.t j = u.t (a.t j)

namespace Nested
variable (h : Nested g u a) (h' : Nested f v b)

include h in
theorem cell (z : ℤ) : g.cell z = a.cell (u.cell z) := by
  obtain ⟨x,y⟩ := u.cell_spec z
  obtain ⟨d,e⟩ := a.cell_spec (u.cell z)
  apply g.cell_eq
  · rw [h]
    exact (u.increasing.monotone d).trans x
  rw [h]
  exact y.trans_le (u.increasing.monotone (by omega))

include h in
omit [NeZero N] [NeZero m] in
theorem index (w : a.Repeats m l) (z : ZMod N) :
    cellIndex g m z = cellIndex a m (cellIndex u l z) := by
  change (g.cell z.val:ZMod m) = cellIndex a m (u.cell z.val:ZMod l)
  rw [cell_cast w,h.cell]

include h h' in
omit [NeZero N] [NeZero m] in
theorem root (w : a.Repeats m l) (s : b.Repeats m l) (z : Site N) :
    cellRoot g f m z = cellRoot a b m (cellRoot u v l z) :=
  Prod.ext (h.index w z.1) (h'.index s z.2)

include h h' in
omit [NeZero m] in
theorem sites (w : a.Repeats m l) (s : b.Repeats m l) (x : Site m) :
    cellSites g f N x = cellUnion u v N (cellSites a b l x) := by
  ext z
  rw [cell_mem,cellUnion_mem,cell_mem,h.root h' w s]

end Nested

end KSVacuum.Uneven.Slab.Elliptic
