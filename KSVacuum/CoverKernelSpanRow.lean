import KSVacuum.CoverKernelSpanShape

/-!
# The coarse weighted row controls the original microscopic faces
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized.Span

open scoped Quaternion
open Atlas TreeChart Multiplicative Mesh
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy Exhaustion.Energy.Flow

variable {k n m l N M T : ℕ}
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] [NeZero k]
  {X Y L o d r p s : ℕ} [NeZero X] [NeZero Y] [NeZero L] [NeZero o]
  {u v : AxisMap r} {u' v' : AxisMap s} {c B β : ℝ}
variable {parent : PeriodicGrid.Family u' v' n m X Y c B β}
  {room : Context X Y L c B β}

/-- Apply the weighted row theorem only after the last step, with the
accumulated pitch. No product of one-step loss factors occurs. -/
theorem Signal.bound {J : Readback d L o} {z : Elliptic.Site o}
    {x : Vert n m l} {R : Edge n m l → Color} {a : Fin 3}
    {mag : ℂ} {elec : Fin 3 → ℂ}
    (w : Signal room parent p J z x R a mag elec)
    (δ : ℝ) (pδ : 0 ≤ δ) (g : Growing x β δ R) :
    ‖mag‖ ≤ curlRate p (cost29 B β) * δ ∧
    ∀ i, i ≠ 2 → ‖elec i‖ ≤ curlRate p (cost29 B β) * δ := by
  obtain ⟨t,τ,ht,lo,hi,obs⟩ := w.reads
  have center : Growing (x.1,x.2.1,ZMod.finEquiv l t) β δ R := by rw [← ht]; exact g
  have row := exponential_row a (x.1,x.2.1) t δ β R center
  rw [← w.center] at row
  have b := (columns parent room.hc l).row_bound J z room.hX room.hY
    parent room.hc room.sf room.rate w.level (-t) _ δ pδ row
  have pr : curlRate p (cost29 B β) * δ =
      δ * (cost29 B β * ((p:ℝ)⁻¹)^2 * Elliptic.loss (p:ℝ)⁻¹) := by
    simp only [curlRate,Elliptic.loss,inv_inv,inv_pow,div_eq_mul_inv]
    ring
  rw [pr]
  constructor
  · rw [obs.1]
    exact b.1 _ ⟨lo,by linarith only [hi,w.level.radius]⟩
  intro i h
  rw [obs.2 i h]
  exact (b.2 i h _ lo hi).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (mul_nonneg (cost29_nonneg room.rate) (sq_nonneg _))
      (loss_ge w.level.radius w.level.le)) pδ)

end KSVacuum.Haar.Forest.Rect.Linearized.Span
