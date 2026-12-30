import KSVacuum.WeakGaussianReadWindow
import KSVacuum.WeakGaussianMorph

/-!
# Reading arbitrary local data on a finite cover of the chart
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


open CircleLog
variable {d n m l q N M T W : ℕ}
  [NeZero N] [NeZero M] [NeZero W] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  {P : Mesh d N M W n m 2} {Q : Mesh d N M T n m l}
  (h : MeshTiling P Q) (hl : l = q*2)

open Uneven.Slab.Elliptic.Exhaustion
variable (hq : 0 < q) (straight : ∀ i, Q.time.axis.t i = i*d)

open TreeChart Hessian.Cover
variable (w : Window d)

variable {T' l' : ℕ} [NeZero T'] [NeZero l'] {R : Mesh d N M T' n m l'}
  (g : MeshTiling P R) (k : MeshTiling Q R)

variable (s' : ∀ i, R.time.axis.t i = i*d)

theorem input_lift (u : 8 < q) (y : P.Residual → ℤ → Color) (s : ℤ) (p : Index)
    (i : R.Residual) (t : ℤ) (a : t/2 ∈ times d p) (b : (R.address i).2.2 = ↑t) :
    localInput h hl hq y s p (k.residual i) = y (g.residual i) (s+t/2) := by
  have d : (Q.address (k.residual i)).2.2 = (t : ZMod l) := by
    rw [← k.address]
    change ZMod.castHom k.parent.time (ZMod l) (R.address i).2.2 = _
    rw [b,map_intCast]
  rw [localInput,residual_join h g k,d,position_residue hl hq,close_time hq u a]

include k s' straight in
theorem read_lift (u : 8 < q) (y : P.Residual → ℤ → Color) (s : ℤ) (a : Fin 3)
    (p : Index) (Y : R.Residual → Color)
    (b : ∀ i t, t/2 ∈ times d p → (R.address i).2.2 = (t : ℤ) →
      Y i = y (g.residual i) (s+t/2)) :
    field (unwound h hl hq w) y s a p = lifted (Linearized.velocity R w Y) a p := by
  have c : R.Same (R.parentCell (linkAt N M T' p).1) 5
      (localInput h hl hq y s p ∘ k.residual) Y := by
    intro i e
    obtain ⟨v,j,f⟩ := e.time
    rw [time_owner s' p,← Int.cast_add] at f
    have d' : (p.1/d+v)/2 ∈ times d p := by
      apply mem_Icc.mpr
      unfold center
      omega
    exact (input_lift h hl hq g k u y s p i _ d' f).trans (b i _ d' f).symm
  rw [read_window h hl hq straight w u]
  change (Linearized.colour (Linearized.velocity Q w _ (linkAt N M T p)) a:ℂ) =
    (Linearized.colour (Linearized.velocity R w Y (linkAt N M T' p)) a:ℂ)
  rw [← velocity_repeat w k,velocity_local R w _ c]

end Cells

end KSVacuum.Weak.Gaussian
