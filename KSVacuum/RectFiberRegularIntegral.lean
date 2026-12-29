import KSVacuum.RectFiberPushforward

/-!
# The exact weighted pushforward restricted to regular children
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable (L : Patch k)
open Atlas.ArrayChart
variable {δ d ε : ℝ} {y : P.Residual → Color}
open scoped ENNReal
open Set
variable (w : Window k) {φ : (Edge N M T → GroupQ) → ℝ≥0∞}
variable {U : Edge N M T → GroupQ}
variable {ψ : (Edge n m l → GroupQ) → ℝ≥0∞}

theorem restrict_pushforward (v : Invariant φ) (f : Measurable φ) (a : Measurable ψ)
    (p : ∀ B, ψ B ≠ ⊤) (δ : ℝ) :
    (∫⁻ U in regular N M T δ ∩ P.sheet w, ψ (P.block U) * φ U
      ∂product probability (Edge N M T)) =
      ∫⁻ B in regular n m l w.parent, ψ B * P.restrictedMass w φ δ B
        ∂product probability (Edge n m l) := by
  have q := P.pushforward w (v.restrict δ) (f.indicator (regular_closed δ).measurableSet) a p
  rw [← setLIntegral_indicator (regular_closed δ).measurableSet]
  simp_rw [indicator_mul_right _ (fun U => ψ (P.block U)) φ]
  refine q.trans ?_
  apply setLIntegral_congr_fun (regular_closed _).measurableSet
  intro B h
  exact congrArg (ψ B * ·) (P.good_integral B w h δ)

theorem regular_pushforward (v : Invariant φ) (f : Measurable φ) (a : Measurable ψ)
    (p : ∀ B, ψ B ≠ ⊤) (b : δ ≤ w.child) :
    (∫⁻ U in regular N M T δ, ψ (P.block U) * φ U ∂product probability (Edge N M T)) =
      ∫⁻ B in regular n m l w.parent, ψ B * P.restrictedMass w φ δ B
        ∂product probability (Edge n m l) := by
  have q : regular N M T δ ⊆ P.sheet w := fun _ h => P.covered w (Curvature.mono h b)
  rw [← inter_eq_left.mpr q]
  exact P.restrict_pushforward w v f a p δ

theorem regular_integral (v : Invariant φ) (f : Measurable φ) (b : δ ≤ w.child) :
    (∫⁻ U in regular N M T δ, φ U ∂product probability (Edge N M T)) =
      ∫⁻ B in regular n m l w.parent, P.restrictedMass w φ δ B
        ∂product probability (Edge n m l) := by
  simpa only [one_mul] using P.regular_pushforward w v f
    (ψ := fun _ => 1) measurable_const (fun _ => ENNReal.one_ne_top) b

end KSVacuum.Haar.Forest.Rect.Mesh
