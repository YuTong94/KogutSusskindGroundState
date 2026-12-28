import KSVacuum.RegularInterpolation

/-!
# A single stationary point and one extension for all admissible restrictions
-/

noncomputable section
open Finset Real MeasureTheory Metric
namespace KSVacuum.Hessian
open Cube.Matrix Matrix Perturbed
open scoped MatrixOrder NNReal

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}
variable {G : Grid I} {R z : ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {A W : (I → ℝ) → ℝ} {S : Set (I → ℝ)}
variable [DecidableEq I] {u : I → ℝ}

def ExpansionOn (E A W : (I → ℝ) → ℝ) (R B a b : ℝ) :=
  ∀ z, 0 < z → 4*B*z ≤ width a z → loss z (width a z) ≤ 1/2 →
    ∀ S, MeasurableSet S → S ⊆ closedBall 0 R → closedBall 0 (width b z) ⊆ S →
    expansion E A W S a z

theorem Family.all_regions (h : Family G α c M V k R L Q)
    (s : Small V α c M k L R)
    (e : ∀ x ∈ closedBall 0 R, E x = E 0 + (∑ i, (chart Q x i)^2)/2)
    (f : Extends Q R A W) (l : Perturbed.Variation (chart Q '' closedBall 0 R) B W)
    (ha : 0 < a) (v : 2*rootCost V α c M k*a ≤ b) :
    ∃ Y, Potential B Y ∧ (∃ D, ∀ x, |Y x| ≤ D) ∧ Extends Q R A Y ∧
      ExpansionOn E A Y R B a b := by
  obtain ⟨Y,y,d,p⟩ := h.extension f l
  refine ⟨Y,y,d,p,?_⟩
  intro z hz j q S m t r
  exact (h.regular_mass s e m t p y hz ha r v j q).expand hz y.cont d

end KSVacuum.Hessian
