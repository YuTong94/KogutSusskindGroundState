import KSVacuum.PinLabels

/-!
# Compact range with level-by-level hypotheses

The initial comparison is at the coarsest level. Each descending
transition is checked only on matching triples. The constant in the
conclusion is independent of the fields, the spectra and the number
of steps.
-/

noncomputable section
open MeasureTheory Real Set Finset
open scoped ENNReal
namespace KSVacuum.Bands
open Transfer Scales

structure Costs where
  E : ℝ
  B : ℝ
  b : ℝ
  D : ℝ
  U : ℝ
  V : ℝ
  C : ℝ
  volume : ℝ
  cutoff : ℝ
  c : ℝ
  hC : 0 ≤ C
  hvol : 0 ≤ volume
  hc : 0 < c

namespace Costs

variable (w : Costs)

def joinLoss := w.D + lossCap w.C w.volume w.c w.cutoff
def factor := exp (-(w.joinLoss + 2*w.U + w.V))
def gapBound (x₀ : ℝ) := compactConstant x₀ w.E w.B w.b w.factor

theorem positive {x₀ : ℝ} (hx : 0 < x₀) : 0 < w.gapBound x₀ :=
  compactConstant_pos hx (exp_pos _)

theorem gap {T B : ℕ → Type*} [∀ i, MeasurableSpace (T i)]
    [∀ i, StandardBorelSpace (T i)] [∀ i, Nonempty (T i)]
    [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableEq (B i × B i)]
    (X : ∀ i, Stage (T i) (B i)) (n : ℕ)
    {μ : Measure (B n)} [MeasureTheory.IsSeparable μ] (r : Rows μ)
    {S : HeatSpectrum} {x₀ x t A : ℝ}
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (ht : 0 < t) (ht' : t ≤ 2)
    (h₁ : FirstScale (S.Z (2*t/x)) (2*t*A) w.E w.B w.b)
    (h₂ : FirstScale (S.Z (4*t/x)) (4*t*A) w.E w.B w.b)
    (hk : Slab r S x t)
    (hfull : r.joint univ univ / S.Q (2*t/x) = 1)
    (hgood : 1 - 1/(1000000 * traceCap w.E w.B w.b) ≤ r.marginal univ / S.Q (2*t/x))
    {v a l : ℕ → ℝ}
    (ha : ∀ i, 0 < a i) (hb : a 0 ≤ w.cutoff) (hs : ∀ i < n, 2*a (i+1) ≤ a i)
    (hv : ∀ i < n, 0 ≤ v i ∧ v i*(a i)^3 ≤ w.volume)
    (hl : ∀ i < n, l i ≤ w.C * v i * (a i^4 + tail w.c (a i)))
    (hbase : (X 0).Dominates (discount w.D))
    (hstep : ∀ i, i < n → (X i).Descent (X (i+1)) (discount (l i)))
    (hL : ∀ A, MeasurableSet A → r.marginal A / S.Q (2*t/x) ≤
      exp w.U * (X n).source.real ((X n).left ⁻¹' A))
    (hR : ∀ A, MeasurableSet A → r.marginal A / S.Q (2*t/x) ≤
      exp w.U * (X n).source.real ((X n).right ⁻¹' A))
    (hT : ∀ A C, MeasurableSet A → MeasurableSet C →
      exp (-w.V) * (X n).target.real ((X n).band ⁻¹' (A ×ˢ C)) ≤
      r.joint A C / S.Q (2*t/x)) :
    w.gapBound x₀ ≤ S.gap := by
  have hx' := hx₀.trans_le hx
  have hq : 0 < S.Q (2*t/x) := zero_lt_one.trans_le (S.Q_ge_one (by positivity))
  have hj : (X n).Dominates (discount w.joinLoss) :=
    iterate X n hbase hstep (losses n w.hC w.hvol w.hc ha hb hs hv hl)
  exact compact_gap r hx₀ hx ht ht' (exp_pos _) h₁ h₂ hk
    (Stage.joins r r hq hj hL hR hT) (r.failure_probability hq hfull hgood) le_rfl

end Costs
end KSVacuum.Bands
