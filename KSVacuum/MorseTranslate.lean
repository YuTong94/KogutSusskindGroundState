import KSVacuum.MorseCubic

/-!
# Stating the logarithmic estimate on unshifted physical coordinates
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

def precise (S : Set (Space I)) (f : Space I → ℝ) (U : Fields (I × Fin 3))
    (R z D a : ℝ) (Y : Fields (I × Fin 3)) :=
  let Z := ∫ x in S, exp (-f x/z - cubic z U x)
  let N := Fintype.card (I × Fin 3)
  0 < Z ∧ |-log Z - (f (point R f)/z - log ((√(2*π*z))^N) + polynomial Y z)| ≤
    82*D*z^4 + 4*N*Scales.tail (a^2/4) z

omit [DecidableEq I] in
theorem translated {S : Set (Space I)} (a : MeasurableSet S) (A : Space I → ℝ) (u : Space I) :
    (∫ x in S, A x) =
      ∫ x in (fun x => u+x) ⁻¹' S, A (u+x) := by
  have m : MeasurableSet ((fun x => u+x) ⁻¹' S) := a.preimage (measurable_const.add measurable_id)
  rw [← integral_indicator a,← integral_indicator m,
    ← integral_add_left_eq_self (S.indicator A) u]
  rfl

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

include q m hz hu j r in
theorem physical
    (a : MeasurableSet S)
    (u : S ⊆ closedBall (point R f) (sampleRadius V α c M R L k))
    (l : closedBall (point R f) (width b z) ⊆ S) :
    precise S f U R z D (innerWidth V α c M b k) (inputs V α c M R k f U) := by
  have d₀ (x : Space I) : dist (point R f+x) (point R f) = dist x 0 := by simp
  let T := (fun x => point R f+x) ⁻¹' S
  have meas : MeasurableSet T := a.preimage (measurable_const.add measurable_id)
  have out : T ⊆ closedBall 0 (sampleRadius V α c M R L k) := by
    intro x hx
    rw [mem_closedBall,← d₀]
    exact mem_closedBall.mp (u (show point R f+x ∈ S from hx))
  have inn : closedBall 0 (width b z) ⊆ T := by
    intro x hx
    apply l
    rwa [mem_closedBall,d₀,← mem_closedBall]
  unfold precise
  rw [translated a _ (point R f)]
  exact t.cubic_estimate hr hc hf d q m hb hz hu j r meas out inn

end Well
end Coordinates

end KSVacuum.Hessian
