import KSVacuum.VarianceSymmetryCover
import KSVacuum.VarianceSymmetryPeriods

/-!
# Fourth-order estimates for the cover limit from period comparisons on the actual grids
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k : ℕ} (w : Window k) {α A B β μ ρ R Q : ℝ}
  (p : 0 < α) (bB : 0 < B) (hρ : 0 < ρ) (ratio₀ : RatioOK k (ratePrice B β))
  (hR : 0 < R) (hμ : 0 < μ) (m₀ : μ ≤ rateOf β)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian


def periodRate (μ δ : ℝ) := entryRate (tensorRate μ) δ

theorem periodRate_pos {δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) : 0 < periodRate μ δ :=
  entryRate_pos (tensorRate_pos hμ) hδ

theorem periodRate_le (hμ : 0 < μ) (δ : ℝ) : periodRate μ δ ≤ μ := by
  have a := tensorRate_pos hμ
  have b : periodRate μ δ ≤ tensorRate μ / 2 :=
    div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
  refine (b.trans (half_le_self a.le)).trans ?_
  unfold tensorRate influenceExponent
  norm_num
  linarith only [hμ]

variable {δ U : ℝ} (hδ : 0 < δ) (hU : 0 ≤ U)
include p bB hρ ratio₀ hR hμ m₀ hδ hU

theorem uniform_cover (A E H : ℝ) (K : ℕ → ℕ → ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d r : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c : ℝ}, P.GridStep g f g₁ f₁ X Y c B β →
      FitsWindow n m l (extractionDepth w α A B β (periodRate μ δ) z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G → LowerSymmetry G →
      ∀ (D : Responses g f c),
      P.ParentBounds w α A (rateOf β) (matrixPrice B β) B D G R
        (curvatureLimit w α A (rateOf β) (matrixPrice B β) B / 2) μ E K →
      ∀ (V : Edge n m l → GroupQ), Round V (threshold ρ (k*z)) →
      ∀ D₁ : Responses g₁ f₁ c,
      ∀ {I : Type} {u : Filter I} [u.NeBot] {t : I → ℕ} {O : I → Entries} {s : I → ℝ},
      PeriodComparisons u t O s
        (P.rescaledJets w α A (rateOf β) (matrixPrice B β) B D G (treeDepth (periodRate μ δ) z))
        (P.extractedScalar w α A (rateOf β) (matrixPrice B β) B D G z)
        (logBox (periodRate μ δ) z) (tensorRate μ) (outputBudget w α A B β R μ E K)
        δ H (U * Fintype.card (Vert n m l) / z) →
      P.CoverPrediction w α A B β ρ z D D₁ G V (limitEntries u O) (limUnder u s)
        (tensorRate μ) (outputBudget w α A B β R μ E K)
        (coverCharge w α A B β ρ R μ E H U K) := by
  have q := periodRate_pos hμ hδ
  have r := periodRate_le hμ δ
  apply ((uniform_window w p bB hρ ratio₀ hR m₀ q r A E K).and
    (power_small zero_lt_one (k:ℝ) zero_lt_one)).mono
  rintro z hz _ ⟨a,b⟩ n m l N M T X Y d r _ _ _ _ _ _ _ _ P g f g₁ f₁ c step sz G hG t s₁ D e V h D₁ I u _ t₀ O s c₀
  have y := a P step sz G hG t s₁ D e V h D₁
  have x : (k:ℝ)*z ≤ 1 := by simpa only [rpow_one] using b
  have l := c₀.scalar_close hδ
  rw [div_mul_eq_mul_div] at l
  exact P.window_to_cover w hμ V hz x q hδ le_rfl hU y (c₀.bounded hδ) (c₀.close hδ) l

end KSVacuum.Haar.Forest.Rect.Mesh
