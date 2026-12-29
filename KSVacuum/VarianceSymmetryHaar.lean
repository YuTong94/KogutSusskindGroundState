import KSVacuum.VarianceSymmetryOneStar
import KSVacuum.VarianceRootHaar
import KSVacuum.VarianceSymmetryTerms
import KSVacuum.VarianceSymmetryTriples

/-!
# Separate gauge invariance at every Haar and interaction root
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
open Jets Perturbed.Variance

def residualFrame (e : P.Residual) := turn (P.rootFrame H e.val.val.1)⁻¹

theorem residual_orthogonal (e : P.Residual) :
    Orthogonal (P.residualFrame H e) := turn_mass _

theorem colour_blocks :
    P.colourFrame H = blocks (P.residualFrame H) := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

variable (a : ‖u‖ < w.free/2)
include b a

theorem haar_frame (r : P.Star ⊕ P.Residual) :
    P.haarRoot w (changeFrame V H) r (P.colourFrame H u) = P.haarRoot w V r u := by
  cases r with
  | inl s =>
    have t := P.starJac_frame H V s w (P.bundle u) b (by rwa [P.bundle_norm])
    rw [haarRoot,haarRoot,P.bundle_colour]
    exact congrArg (fun x : ℝ => log |x|⁻¹) t
  | inr e =>
    rw [haarRoot,haarRoot,P.bundle_colour]
    exact congrArg log (free_turn (P.rootFrame H e.val.val.1)⁻¹ (P.bundle u e))

theorem rootAction_frame {d : ℕ} {F : Coefficient d}
    (v : Controlled F α A) (l : 0 < α) (q : Isotropic F) (x : Vert N M T) :
    P.rootAction w F (changeFrame V H) x (P.colourFrame H u) = P.rootAction w F V x u := by
  rw [rootAction,rootAction,P.bundle_colour,
    P.fields_frame H V w (P.bundle u) b (by rwa [P.bundle_norm])]
  exact evaluate_frame v l _ _ _ q

include p s₀ in
theorem listed_frame (q : LowerSymmetry G) (x : Vert N M T)
    (j : ℕ) (hj : j ∈ Icc 1 4) (d : ℕ) (hd : d ∈ Icc 2 (10-2*j)) :
    P.rootAction w (G j d) (changeFrame V H) x (P.colourFrame H u) =
      P.rootAction w (G j d) V x u := by
  have v := q j hj d hd
  rw [mem_Icc] at hj hd
  exact P.rootAction_frame H V w b u a
    (s₀ j d (by unfold Local.Listed; omega) (by simp; omega)) p v x

end KSVacuum.Haar.Forest.Rect.Mesh
