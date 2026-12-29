import KSVacuum.MorseControl

/-!
# Locality of all four transformed inputs from the original terms and chart estimates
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
variable {ε B₀ C₀ D₀ : ℝ} {j : ℕ}

namespace Well
variable (t : Well G α c M V R L k f)
  (hr : 0 < R) (hc : R ≤ cubeSize V α c M L k)
  (hf : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ f z)
  (ha : ∀ z ∈ closedBall 0 R, ContDiffAt ℝ ∞ A z)
variable (ct : ChartBounds G ε C₀ D₀ R (clipRadius V α c M R k) f)
  (l : ∀ i ≤ 3, ∀ x ∈ closedBall 0 R, Spatial G ε 8 B₀ x (U i))
  (pairs : ∀ i j : I × Fin 3, i.1 = j.1 → G.d i j = 0)
include t hr hc ct l

theorem inner_terms (hj : j ≤ 3)
    {x : Space I} (hx : x ∈ closedBall 0 (2*clipRadius V α c M R k)) :
    Spatial G (scalarRate ε 7) 8 (innerCost V ε B₀ C₀ D₀ k) x (source R f U j ∘ inverseField R f) := by
  have a := (t.averaged_family.inner_inverse (contractions hr.le hc).2 (half_pos hr) x hx).1
  exact (ct.source_spatial l t.half hj a).compose ct.rate t.family.geometry t.family.volume
    ct.inverseSize (ct.inverse x hx)

include hf pairs

theorem local_inputs :
    LocalData G (inputRate ε) (inputCost V ε B₀ C₀ D₀ (clipRadius V α c M R k) k)
      (inputs V α c M R k f U) := by
  have e (x : Space I) (j : ℕ) (hj : j ≤ 3) :
      Spatial G (inputRate ε) 8 (inputCost V ε B₀ C₀ D₀ (clipRadius V α c M R k) k) x
        (inputs V α c M R k f U j) := by
    rw [t.input_formula hr hc hf]
    have a := t.clip_pos hr
    exact (t.inner_terms hr hc ct l hj (truncate_mem a x)).compose (scalar_rate ct.rate 7)
      t.family.geometry t.family.volume (clipCost_pos a 8) (Radial.localized a x pairs _ _)
  exact ⟨(e 0 0 (by decide)).pos,e⟩

end Well
end Coordinates

end KSVacuum.Hessian
