import KSVacuum.VarianceSymmetryDensity
import KSVacuum.RectBulkOrders
import KSVacuum.RectGaugeLinear

/-!
# Adjoint invariance of the lower-order interactions and log Jacobian
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart
open TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {k n m l N M T : ℕ}
variable (P : Mesh k N M T n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (w : Window k)
variable {α A : ℝ} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (b : Curvature V w.parent) (u : P.Scalar → ℝ)

/-- Isotropy is needed only for the terms that occur in the four lower orders. -/
def LowerSymmetry (G : Entries) : Prop :=
  ∀ j ∈ Icc 1 4, ∀ d ∈ Icc 2 (10-2*j), Isotropic (G j d)

variable (s₁ : LowerSymmetry G) (h : ‖u‖ < w.free/2)

include b h

theorem logJac_frame :
    P.logJac (changeFrame V H) w (P.colourFrame H u) = P.logJac V w u := by
  rw [logJac,logJac,P.bundle_colour,P.jacobi_frame H V w (P.bundle u) b (by rwa [P.bundle_norm])]

include s₀ p s₁

theorem interaction_frame (j : ℕ) (hj : j ∈ Icc 1 4) :
    P.interaction G (changeFrame V H) w j (P.colourFrame H u) =
      P.interaction G V w j u := by
  simp only [interaction,P.bundle_colour,P.fields_frame H V w (P.bundle u) b (by rwa [P.bundle_norm])]
  refine sum_congr rfl fun d hd => ?_
  have a := s₁ j hj d hd
  rw [mem_Icc] at hj hd
  exact term_frame (s₀ j d (by unfold Local.Listed; omega) (by simp; omega)) p _ _ a

theorem lower_frame (i : ℕ) :
    P.lowerTerms G (changeFrame V H) w i (P.colourFrame H u) =
      P.lowerTerms G V w i u := by
  by_cases e : i = 0
  · subst i
    simp only [lowerTerms,↓reduceIte,P.interaction_frame H V w s₀ p b u s₁ h 1 (by decide),
      P.logJac_frame H V w b u h]
  by_cases r : i ≤ 3
  · simp only [lowerTerms,ite_eq_right e,ite_eq_left r]
    exact P.interaction_frame H V w s₀ p b u s₁ h _ (by rw [mem_Icc]; omega)
  simp only [lowerTerms,ite_eq_right e,ite_eq_right r]

end KSVacuum.Haar.Forest.Rect.Mesh
