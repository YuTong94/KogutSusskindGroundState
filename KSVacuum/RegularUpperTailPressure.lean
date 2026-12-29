import KSVacuum.RegularUpperTailSum

/-!
# Absorbing a bounded or logarithmic pressure cost without a volume ratio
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
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

variable {δ κ P V₀ : ℝ} {D₀ : ℕ → ℝ}

def UnequalCut (δ V₀ E b : ℝ) :=
  Scales.constant (δ/2) 1 * b ≤ 1/4 ∧
  faceLossPrice (δ/2/2/2) * V₀ * b ≤ 1/4 ∧
  E ≤ δ/2/2/2 * b ^ (-Scales.q)

theorem UnequalCut.smaller {x b : ℝ} (e : UnequalCut δ V₀ E b)
    (k : 0 < δ) (v : 0 ≤ V₀) (p : 0 < x) (u : x ≤ b) :
    UnequalCut δ V₀ E x :=
  ⟨(mul_le_mul_of_nonneg_left u (Scales.constant_pos (half_pos k) 1).le).trans e.1,
    (mul_le_mul_of_nonneg_left u (mul_nonneg
      (faceLossPrice_pos (half_pos (half_pos (half_pos k)))).le v)).trans e.2.1,
    e.2.2.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos p u (by norm_num [Scales.q])) (by positivity))⟩

theorem unequal_cut (k : 0 < δ) (V₀ E : ℝ) (j : ℕ) :
    Weak.small (fun b => UnequalCut δ V₀ (E * Weak.R b ^ j) b) := by
  have a (K : ℝ) : Weak.small (fun b => K * b ≤ 1/4) := by
    simpa only [pow_zero,mul_one,rpow_one] using
      Weak.eventual_decay zero_lt_one K 0 (by norm_num : (0:ℝ) < 1/4)
  have e := Weak.eventual_tail (half_pos (half_pos (half_pos k))) 0 E j
  simp only [zero_add] at e
  exact (a _).and ((a _).and e)

theorem unequal_compact (k : 0 < δ) (V₀ E : ℝ) :
    Weak.small (UnequalCut δ V₀ E) := by
  simpa only [pow_zero,mul_one] using unequal_cut k V₀ E 0

theorem unequal_shrinking (k : 0 < δ) (v : 0 ≤ V₀) (E : ℝ) :
    Weak.small (fun x => ∀ b : ℝ, 0 < b → b ≤ x/(Weak.R x)^2 →
      UnequalCut δ V₀ (E * Weak.R x ^ 7) b) := by
  apply ((unequal_cut k V₀ E 7).and (Weak.log_large 0)).mono
  rintro x p _ ⟨e,h⟩ b y u
  exact e.smaller k v y (u.trans (div_le_self p.le
    (one_le_pow₀ ((le_max_left 1 0).trans h))))

theorem absorb_pressure {x : ℝ} (e : E ≤ κ/2 * x ^ (-Scales.q)) :
    exp E * Scales.tail κ x ≤ Scales.tail (κ/2) x := by
  rw [Scales.tail,Scales.tail,← exp_add,exp_le_exp]
  linarith only [e]

end KSVacuum.Haar.Forest.Rect.Mesh
