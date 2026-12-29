import KSVacuum.MorseTranslate

/-!
# One fourth-order bound for all small spacings and all admissible measurable sets
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix Perturbed Perturbed.Radial
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {α c M a b L V B R : ℝ} {k : ℕ}
  {G : Grid (I × Fin 3)} {Q : Space I → Mat (I × Fin 3)}
  {f E A W : Space I → ℝ}

namespace Coordinates
open Perturbed.Variance
variable {U : Fields (I × Fin 3)} {z D C : ℝ}
variable {S : Set (Space I)}
namespace Well
variable (t : Well G α c M V R L k f)
  (hr : 0 < R) (hc : R ≤ cubeSize V α c M L k)
  (hf : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ f z)
  (ha : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ A z)
variable (d : ∀ j, ∀ x ∈ closedBall 0 R, ContDiffAt ℝ ∞ (U j) x)
  (q : GradientPrice (inputs V α c M R k f U) B)
  (m : Price (inputs V α c M R k f U) D)
  (hb : 0 < b) (hz : 0 < z) (hu : z ≤ 1)
  (j : 4*(4*B)*z ≤ width (innerWidth V α c M b k) z)
  (r : loss z (width (innerWidth V α c M b k) z) ≤ 1/2)
include t hr hc hf d hb

omit hb in
theorem fixed_prices :
    ∃ B D, GradientPrice (inputs V α c M R k f U) B ∧ Price (inputs V α c M R k f U) D := by
  have e := t.regular_inputs hr hc hf d
  obtain ⟨b,a⟩ := e.gradient_price (t.compact_pin hr)
  obtain ⟨c,r⟩ := e.price (t.compact_pin hr)
  exact ⟨b,c,a,r⟩

theorem fixed_volume :
    ∃ H, 0 ≤ H ∧ Weak.small (fun z => ∀ S : Set (Space I), MeasurableSet S →
      S ⊆ closedBall (point R f) (sampleRadius V α c M R L k) →
      closedBall (point R f) (width b z) ⊆ S →
      let Z := ∫ x in S, exp (-f x/z - cubic z U x)
      let P := polynomial (inputs V α c M R k f U) z
      0 < Z ∧ |-log Z - (f (point R f)/z - log ((√(2*π*z))^Fintype.card (I × Fin 3)) + P)| ≤
        H*z^4) := by
  obtain ⟨B,D,q,m⟩ := t.fixed_prices hr hc hf d
  have ha := (t.widths hb).1
  have hD := m.nonneg
  have hp := Scales.constant_pos (show 0 < (innerWidth V α c M b k)^2/4 by positivity) 4
  refine ⟨82*D + 4*Fintype.card (I × Fin 3)*Scales.constant ((innerWidth V α c M b k)^2/4) 4,
    by positivity,?_⟩
  apply (Perturbed.threshold (4*B) ha).mono
  rintro z hz hu ⟨j,r⟩ S a o i
  obtain ⟨e,w⟩ := t.physical hr hc hf d q m hb hz hu.le j r a o i
  refine ⟨e,w.trans ?_⟩
  rw [add_mul,mul_assoc (4*_) _ (z^4)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Scales.tail_le (by positivity) hz 4) (by positivity))

end Well
end Coordinates

end KSVacuum.Hessian
