import KSVacuum.VarianceSymmetryCost
import KSVacuum.RectInfluenceObservables

/-!
# From a gauge-field exterior estimate and local derivative bounds to influence of an angle
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Perturbed.Variance.Roots

def jetRadius (R δ : ℝ) := min (R/2) (δ/12)

theorem jetRadius_pos {R δ : ℝ} (a : 0 < R) (b : 0 < δ) : 0 < jetRadius R δ :=
  lt_min (half_pos a) (by positivity)

variable {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
  {δ R μ C : ℝ} {K : ℕ → ℝ} (x : Vert n m l) (F : (Edge n m l → GroupQ) → ℝ)

theorem jet_curvature {Y : Edge n m l → Color} (h : ‖Y‖ ≤ jetRadius R δ) :
    Curvature (shiftedParent 1 Y) δ := by
  refine (nearby_curvature (trivial n m l) (show 0 ≤ 3*‖Y‖ by positivity)
    (shifted_dist (X := Y))).mono ?_
  linarith only [h.trans (min_le_right ..)]

theorem costed_influence (a : 0 < R) (b : 0 < δ) (p : 0 < μ) (q : 0 ≤ C)
    (h : ∀ X, ‖X‖ < R → Costed K X (fun Y => F (shiftedParent 1 Y)))
    (e : ∀ S V W, Curvature V δ → Curvature W δ → Agree x S V W →
      |F V - F W| ≤ C * exp (-(μ*S))) :
    Influence x (jetRadius R δ) μ C K (fun Y => F (shiftedParent 1 Y)) := by
  have r : jetRadius R δ < R := (min_le_left ..).trans_lt (half_lt_self a)
  refine ⟨jetRadius_pos a b,p,q,fun X hX _ => (h X (hX.trans_lt r)).smooth.of_le (by simp),
    fun X hX _ _ => (h X (hX.trans_lt r)).bound _,?_⟩
  intro S X hX
  have z : ‖keep x S X‖ ≤ jetRadius R δ :=
    ((keep x S).le_opNorm X).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (keep_norm x S)).trans hX)
  rw [Real.norm_eq_abs]
  exact e S _ _ (jet_curvature hX) (jet_curvature z) (keep_agree x S 1 X)

end KSVacuum.Haar.Forest.Rect.Mesh
