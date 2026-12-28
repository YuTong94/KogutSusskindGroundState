import KSVacuum.EllipticCellGroup

/-!
# A common seven-cell neighborhood for the four boundary readbacks
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k r m N : ℕ} [NeZero N] [NeZero m]
variable {B R α c t H : ℝ} {z y : Site N} {v : Nodes N} {M : Nodes N →ₗ[ℂ] Nodes m}
variable {P Q U V : Slice N} {a : Fin 3}
open MeasureTheory Hessian
variable {g f : AxisMap k} {D : Readback k N m}
variable {j l : Site m} {Z : Finset (Site N)}

theorem Level.full (hk : 0 < k) : Level k k 1 := ⟨hk,le_rfl,mul_one _⟩

theorem box_in_cells (h : g.Regular m N) (p : f.Regular m N)
    (e : (PlaneGrid m).d l j ≤ 1) :
    box k (4*1) (anchor g f N l) ⊆ cellUnion g f N (box 1 7 j) := by
  intro x hx
  rw [cellUnion_mem,mem_box,Nat.cast_one,one_mul]
  let y := cellRoot g f m x
  have t := (PlaneGrid N).tri (anchor g f N l) x (anchor g f N y)
  have r : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by have := g.large; omega)
  have b : (PlaneGrid m).d l y ≤ 6 := by
    apply le_of_mul_le_mul_left _ r
    apply (anchor_separation h p l y).trans
    exact t.trans (by linarith only [mem_box.mp hx,cell_dist h.toRepeats p.toRepeats x])
  change (PlaneGrid m).d j y ≤ 7
  rw [Grid.flip] at e
  exact ((PlaneGrid m).tri j l y).trans (by linarith)

namespace Readback

def Localized (D : Readback k N m) (j : Site m) (Z : Finset (Site N)) :=
  ∀ l, (PlaneGrid m).d l j ≤ 1 → ∀ a b (v : Nodes N),
    ‖D.get a b v l‖ ≤ 16 * ‖cut Z v‖

theorem local_cells (h : g.Regular m N) (p : f.Regular m N)
    (d : D.root = anchor g f N) (j : Site m) :
    D.Localized j (cellUnion g f N (box 1 7 j)) := by
  intro l e a b v
  have w := D.support a b l
  rw [d] at w
  have hk := g.large
  exact (w.window (Level.full (by omega)) v).trans
    (mul_le_mul_of_nonneg_left (cut_mono (box_in_cells h p e) v) (by norm_num))

theorem Localized.edge (b : D.Localized j Z) (e : (PlaneGrid m).d l j ≤ 1)
    (a : Fin 3) (v : Nodes N) : ‖D.edge a v l‖ ≤ 16 * ‖cut Z v‖ :=
  b l e _ _ v

end Readback

end KSVacuum.Uneven.Slab.Elliptic
