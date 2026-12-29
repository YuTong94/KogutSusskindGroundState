import KSVacuum.RegularUpperPressureMass

/-!
# Log partition comparison at a retained scale
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}
variable {L H R θ D γ J K : ℝ}

open TreeChart.RegularAction

theorem pressure_error {N T A₁ A₂ Z : ℝ} (p : 1 ≤ N) (t : 1 ≤ T) (w : E ≤ L * N)
    (a : 0 ≤ A₁) (b : 0 ≤ A₂)
    (lower : S-E - A₁ * N + -A₂ * N * T ≤ Z)
    (upper : Z ≤ log 2 + (S+E + H * N)) :
    |Z-S| ≤ (2*|L| + |H| + A₁ + A₂ + |log 2|) * N * T := by
  have c := le_trans zero_le_one p
  have d := le_trans zero_le_one t
  have x := le_mul_of_one_le_right
    (show 0 ≤ (2*|L| + |H| + A₁ + |log 2|) * N by positivity) t
  have y := le_mul_of_one_le_right (abs_nonneg (log 2)) p
  have r := mul_le_mul_of_nonneg_right (le_abs_self L) c
  have h := mul_le_mul_of_nonneg_right (le_abs_self H) c
  rw [abs_le]
  constructor
  · linarith only [lower,w,x,r,mul_nonneg (abs_nonneg H) c,
      mul_nonneg (abs_nonneg L) c,mul_nonneg (abs_nonneg (log 2)) c]
  · linarith only [upper,w,x,r,h,y,le_abs_self (log 2),mul_nonneg (abs_nonneg L) c,
      mul_nonneg a c,mul_nonneg (mul_nonneg b c) d]

namespace GridRun
variable {t : GridRun X Y c B β n} {i : ℕ}
  {scale scalar price : ℕ → ℝ} {G : ℕ → Entries}
  (s : t.HistorySteps α A ρ scale G scalar price)
  {φ : (t.level 0).Links → ℝ≥0∞} (m : Measurable φ)
  (hi : i ≤ n)
  (h : (t.level i).Tracked ρ (scale i) (G i) S E (t.historyDensity scale ρ φ i hi))
  (p : 0 < α) (b : 0 < scale i) (u : scale i ≤ 1) (g : Series.Admissible (G i) α C)
  (q : 0 < γ) (a : Assignment (t.level i).D γ J K) (v : MomentReady ρ (scale i))
include s m h p b u g q a v

theorem HistorySteps.log_partition (d : E ≤ L * (t.level i).sites) (k : 0 ≤ θ)
    (lo : ∀ x ∈ (t.level i).good ρ (scale i),
      θ * wilson x / scale i - H * (t.level i).sites ≤ (t.level i).energy (G i) (scale i) x)
    (f : (t.level 0).partition φ ≠ ⊤)
    (loss : ((t.level 0).law φ).real (t.passes scale ρ i hi)ᶜ ≤ 1/2) :
    |log ((t.level 0).partition φ).toReal - S| ≤
      pressureCost α C γ J H L * (t.level i).sites * log (2/scale i) := by
  have e := s.partition_pos m hi h p b u g q a v
  have j := historyExp_log f (ENNReal.toReal_pos e.ne' f)
  have lower := setLIntegral_le_lintegral (μ := (t.level 0).haar) (t.passes scale ρ i hi) φ
  have upper := GridLevel.partition_of_half e f (t.passes_measurable _ _ hi) loss
  rw [s.pass_total m hi] at lower upper
  refine pressure_error (t.level i).site_one v.2.2 d (upperPrice_nonneg α C γ J)
    (mul_nonneg (by norm_num) (ballPrice_pos ballChart).le) ?_ ?_
  · rw [← historyExp_le,j]
    exact (h.mass_lower p b u g q a v).trans lower
  · rw [← historyExp_le,j,historyExp_add]
    exact upper.trans (mul_le_mul_right (h.mass_coercive b k lo) _)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
