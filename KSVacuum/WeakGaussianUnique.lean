import KSVacuum.WeakGaussianLocalRows
import KSVacuum.WeakQuotientUnique

/-!
# The inverse quotient field is the winding lift evaluated on the base sheet
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


open CircleLog TreeChart TreeChart.Twisted QuotientVolume Torus
variable {d n l q N W : ℕ}
  [NeZero N] [NeZero W] [NeZero n] [NeZero l] [NeZero d]
  {P : Mesh d N N W n n 2} {Q : Mesh d N N (l*d) n n l}
  (h : MeshTiling P Q) (hl : l = q*2) (hq : 0 < q)
  (straight : ∀ i, Q.time.axis.t i = i*d)
  (w : Window d) (u : 8 < q) (e : W = 2*d)
  (aligned : Torus.Aligned Q) (Ω : GroupQ)
  {K : Type} [Fintype K] (label : K ≃ Aligned.FreeSlots Q)
  (z : K → ℝ) (y : Space P.Residual q × Fin 3 → ℝ)
  (indices : ∀ i a, z (label.symm (i,a)) = y (labels h hl i,a))

omit [NeZero d] [NeZero W] [NeZero n] in
theorem circle_row (A : Edge N N l → ℍ) (i : Edge N N l) (a : Fin 3) :
    toCircle A (rowIndex N l (i,a)) = Linearized.colour (A i) a := by
  change Linearized.colour (A ((circleLabel N l).symm (circleLabel N l i))) a = _
  rw [Equiv.symm_apply_apply]

def candidate :=
  restrictField N N (l*d) (chartLift h hl hq w (continuation hq (rotation Ω) y))

theorem zero_colour : Linearized.colour 0 = 0 := by
  funext i
  fin_cases i <;> simp [Linearized.colour]

theorem candidate_skew : Linearized.Skew (candidate h hl hq w Ω y) :=
  fun _ => chart_skew h hl hq w _ _

include straight u e in
theorem candidate_unfold :
    unfoldField Ω (candidate h hl hq w Ω y) =
      chartLift h hl hq w (continuation hq (rotation Ω) y) :=
  chart_unfold h hl hq straight w u e (by rw [hl,e,mul_assoc]) Ω y

include straight u e indices in
theorem physical_field :
    fromCircle ((aligned.physical Ω label).U d (NeZero.pos d) z) =
      candidate h hl hq w Ω y := by
  let A := candidate h hl hq w Ω y
  have sk := candidate_skew h hl hq w Ω y
  have b : toCircle A = (aligned.physical Ω label).U d (NeZero.pos d) z := by
    apply aligned.U_unique Ω label straight
    · intro r a
      rw [circle_row]
      unfold A candidate
      rw [restrict_tree]
      rw [zero_colour]; rfl
    · intro j
      rw [circle_row]
      unfold A candidate
      rw [restrict_free h hl hq straight w u rfl,Linearized.colour_embed,← indices,
        Prod.mk.eta,Equiv.symm_apply_apply]
    rw [readCircle,fromCircle_to A sk,TreeChart.Twisted.read]
    unfold A
    rw [candidate_unfold h hl hq straight w u e,chart_readout h hl hq straight w u]
    funext i
    simp [toCircle,restrictField,zero_colour]
  rw [← b,fromCircle_to A sk]

end Cells

end KSVacuum.Weak.Gaussian
