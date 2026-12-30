import KSVacuum.WeakGaussianKernelRows
import KSVacuum.WeakGaussianReadLift
import KSVacuum.WeakGaussianRotation
import KSVacuum.WeakMaxwellEnergy

/-!
# Lifting the zero-output free field to arbitrary temporal inputs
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

open TreeChart.Twisted
variable (u : 8 < q) (y : P.Residual → ℤ → Color)

def chartLift (p : Index) : ℍ :=
  Linearized.velocity Q w (localInput h hl hq y 0 p) (linkAt N M T p)

theorem chart_skew (p : Index) : (chartLift h hl hq w y p).re = 0 :=
  (Linearized.curve_tangent Q w _).real_zero _

include u straight in
theorem chart_read (p : Index) (Y : Q.Residual → Color)
    (b : ∀ i t, t/2 ∈ times d p → (Q.address i).2.2 = (t : ℤ) → Y i = y (h.residual i) (t/2)) :
    chartLift h hl hq w y p = Linearized.velocity Q w Y (linkAt N M T p) := by
  apply velocity_local
  intro i a
  obtain ⟨v,j,f⟩ := a.time
  rw [time_owner straight p,← Int.cast_add] at f
  have z : (p.1/d+v)/2 ∈ times d p := by
    apply mem_Icc.mpr
    unfold center
    omega
  rw [localInput,f,position_residue hl hq,close_time hq u z,zero_add,b i _ z f]

include u straight in
theorem chart_near (p r : Index) (a : p.1/d-1 ≤ r.1/d ∧ r.1/d ≤ p.1/d+1) :
    chartLift h hl hq w y p = Linearized.velocity Q w
      (localInput h hl hq y 0 r) (linkAt N M T p) := by
  apply velocity_local
  intro i b
  obtain ⟨v,j,f⟩ := b.time
  rw [time_owner straight p,← Int.cast_add] at f
  have z : (p.1/d+v)/2 ∈ times d p := by
    apply mem_Icc.mpr
    unfold center
    omega
  have t : (p.1/d+v)/2 ∈ times d r := by
    apply mem_Icc.mpr
    unfold center
    omega
  rw [localInput,localInput,f,position_residue hl hq,close_time hq u z,close_time hq u t]

include u straight in
theorem chart_component (a : Fin 3) (p : Index) :
    TreeChart.Twisted.component (chartLift h hl hq w y) a p =
      field (unwound h hl hq w) y 0 a p :=
  (read_window h hl hq straight w u y 0 a p).symm

end Cells

end KSVacuum.Weak.Gaussian
