import KSVacuum.WeakGaussianStride

/-!
# The free chart respects the closing rotation on every spatial winding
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

theorem translated_action (Ω : GroupQ) (z : Space P.Residual q × Fin 3 → ℝ)
    (r : ℤ) (p : Index) :
    chartLift h hl hq w (translate (continuation hq (rotation Ω) z) (r*q)) p =
      Oscillator.Colour.turn (Ω^r) (chartLift h hl hq w (continuation hq (rotation Ω) z) p) := by
  let Y := localInput h hl hq (continuation hq (rotation Ω) z) 0 p
  have a : localInput h hl hq (translate (continuation hq (rotation Ω) z) (r*q)) 0 p =
      simultaneous (Ω^r) Y := by
    funext i
    rw [simultaneous_apply]
    unfold Y localInput translate
    rw [add_comm (r*(q:ℤ)),continued_add,rotation_power]
  rw [chartLift,a,velocity_turn,adj_turn]
  rfl

include straight u in
theorem chart_winding (e : W = 2*d) (f : T = q*W) (Ω : GroupQ)
    (z : Space P.Residual q × Fin 3 → ℝ) :
    Winding N M T Ω (chartLift h hl hq w (continuation hq (rotation Ω) z)) := by
  intro r p
  have a : Energy.stride T N M r = Energy.stride W N M (r.1*q,r.2) := by
    simp [Energy.stride,f,mul_assoc]
  rw [a,chart_stride h hl hq straight w u _ e]
  exact translated_action h hl hq w Ω z r.1 p

include straight u in
theorem chart_unfold (e : W = 2*d) (f : T = q*W) (Ω : GroupQ)
    (z : Space P.Residual q × Fin 3 → ℝ) :
    unfoldField Ω (restrictField N M T
      (chartLift h hl hq w (continuation hq (rotation Ω) z))) =
        chartLift h hl hq w (continuation hq (rotation Ω) z) :=
  Winding.recover _ _ (chart_winding h hl hq straight w u e f Ω z)

end Cells

end KSVacuum.Weak.Gaussian
