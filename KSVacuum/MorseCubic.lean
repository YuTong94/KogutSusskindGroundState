import KSVacuum.MorseComponents

/-!
# Cubic logarithmic estimate with a common price and explicit cut loss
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

include q hz hu j r in
theorem cubic_expansion
    (a : MeasurableSet S) (u : S ⊆ closedBall 0 (sampleRadius V α c M R L k))
    (l : closedBall 0 (width b z) ⊆ S) :
    expansion (shifted R f f) (shifted R f (cubic z U)) (cubic z (inputs V α c M R k f U))
      S (innerWidth V α c M b k) z := by
  have e := t.regular_inputs hr hc hf d
  have yp := e.uniform_tilt (t.compact_pin hr) q ⟨hz.le,hu⟩
  obtain ⟨C,_,a₁⟩ := (e.cubic_reg z).bounded (t.compact_pin hr)
  have p := t.averaged_family.representative_ae (half_pos hr) (shifted R f (cubic z U)) u
  rw [cubic_inputs] at yp a₁ ⊢
  exact (t.averaged_family.local_mass (contractions hr.le hc).2 t.morse_identity a
    (u.trans (closedBall_subset_closedBall integration_le)) p yp hz (t.widths hb).1 l
    (t.widths hb).2 j r).expand hz yp.cont ⟨C,a₁⟩

include q m hz hu j r in
theorem cubic_estimate
    (a : MeasurableSet S) (u : S ⊆ closedBall 0 (sampleRadius V α c M R L k))
    (l : closedBall 0 (width b z) ⊆ S) :
    let Z := ∫ x in S, exp (-f (point R f + x)/z - cubic z U (point R f + x))
    let P := polynomial (inputs V α c M R k f U) z
    let N := (Fintype.card (I × Fin 3) : ℝ)
    0 < Z ∧ |-log Z - (f (point R f)/z - log ((√(2*π*z))^Fintype.card (I × Fin 3)) + P)| ≤
      82*D*z^4 + 4*N*Scales.tail ((innerWidth V α c M b k)^2/4) z := by
  have e := t.cubic_expansion hr hc hf d q hb hz hu j r a u l
  have w := (t.regular_inputs hr hc hf d).restricted (t.compact_pin hr) m hz hu e
  simp only [shifted,add_zero] at w
  exact w

end Well
end Coordinates

end KSVacuum.Hessian
