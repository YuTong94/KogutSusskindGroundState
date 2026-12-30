import KSVacuum.WeakQuotientRestore

/-!
# Linearity of the forest-gauge lift and the kernel contribution
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval.Anchors

open Haar KSVacuum.QuotientVolume.Circle
open scoped ENNReal
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M} {a : Anchors hn hm}
    {I J Z : Type} [Fintype I] [Fintype J] [MeasureSpace Z]
    {hd : 0 < d} {τ : Fin S → Fin S} {R : Twist S} {w : a.Crossings}
    {b : Block.Data I J (a.Lost S d → ℝ) (Data N (S*d)) (Data M S) Z}
    {read : Data N (S*d) → Data M S}

namespace Adapted

variable [AddCommGroup Z] (h : Adapted w hd τ R b read)
    (f : ∀ x y, b.free (x+y) = b.free x + b.free y)

include h f

theorem block_add (x y : Data N (S*d)) :
    b.block d hd (x+y) = b.block d hd x + b.block d hd y := by
  rw [h.block,h.block,h.block,h.forest_add,h.read_add,w.place_add,h.forest_add]
  simp only [Prod.fst_add,Prod.snd_add]
  rw [add_sub_add_comm,f]
  rfl

theorem restore_add (x y : Data M S) (u v : Z) :
    b.restore d hd (x+y) (u+v) = b.restore d hd x u + b.restore d hd y v := by
  apply (b.block d hd).injective
  rw [h.block_add f,b.restore_block,b.restore_block,b.restore_block]
  exact Prod.ext (by simp) rfl

theorem restore_sum (y : Data M S) (z : Z) :
    b.restore d hd y z = b.L d hd y + b.U d hd z := by
  rw [Block.Data.L,Block.Data.U,← h.restore_add f,add_zero,zero_add]

theorem U_add (u v : Z) : b.U d hd (u+v) = b.U d hd u + b.U d hd v := by
  unfold Block.Data.U
  rw [← h.restore_add f,add_zero]

theorem L_add (x y : Data M S) : b.L d hd (x+y) = b.L d hd x + b.L d hd y := by
  unfold Block.Data.L
  rw [← h.restore_add f,add_zero]

end Adapted

end KSVacuum.QuotientVolume.Interval.Anchors
