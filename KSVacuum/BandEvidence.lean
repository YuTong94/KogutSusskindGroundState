import KSVacuum.CompactRange

/-!
# Data for a compact-range argument at one count

The cost record is fixed across counts. Spaces, band maps, the number
of steps, time, energy shift and nominal spacings may all vary.
-/

noncomputable section
open MeasureTheory Real Set
namespace KSVacuum.Bands
open Transfer Scales

structure Evidence (w : Costs) (x : ℝ) (S : HeatSpectrum) where
  T : ℕ → Type
  B : ℕ → Type
  [mt : ∀ i, MeasurableSpace (T i)]
  [st : ∀ i, StandardBorelSpace (T i)]
  [ne : ∀ i, Nonempty (T i)]
  [mb : ∀ i, MeasurableSpace (B i)]
  [eq : ∀ i, MeasurableEq (B i × B i)]
  X : ∀ i, Stage (T i) (B i)
  n : ℕ
  μ : Measure (B n)
  [sep : MeasureTheory.IsSeparable μ]
  r : Rows μ
  t : ℝ
  A : ℝ
  pos : 0 < t
  time : t ≤ 2
  short : FirstScale (S.Z (2*t/x)) (2*t*A) w.E w.B w.b
  long : FirstScale (S.Z (4*t/x)) (4*t*A) w.E w.B w.b
  slab : Slab r S x t
  full : r.joint univ univ / S.Q (2*t/x) = 1
  good : 1 - 1/(1000000 * traceCap w.E w.B w.b) ≤ r.marginal univ / S.Q (2*t/x)
  a : ℕ → ℝ
  v : ℕ → ℝ
  l : ℕ → ℝ
  spacing : ∀ i, 0 < a i
  coarse : a 0 ≤ w.cutoff
  step : ∀ i < n, 2*a (i+1) ≤ a i
  volume : ∀ i < n, 0 ≤ v i ∧ v i*(a i)^3 ≤ w.volume
  loss : ∀ i < n, l i ≤ w.C * v i * (a i^4 + tail w.c (a i))
  fill : (X 0).Dominates (discount w.D)
  matchBands : ∀ i, i < n → (X i).Descent (X (i+1)) (discount (l i))
  left : ∀ A, MeasurableSet A → r.marginal A / S.Q (2*t/x) ≤
    exp w.U * (X n).source.real ((X n).left ⁻¹' A)
  right : ∀ A, MeasurableSet A → r.marginal A / S.Q (2*t/x) ≤
    exp w.U * (X n).source.real ((X n).right ⁻¹' A)
  target : ∀ A C, MeasurableSet A → MeasurableSet C →
    exp (-w.V) * (X n).target.real ((X n).band ⁻¹' (A ×ˢ C)) ≤ r.joint A C / S.Q (2*t/x)

theorem Evidence.gap {w : Costs} {x₀ x : ℝ} {S : HeatSpectrum} (h : Evidence w x S)
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) : w.gapBound x₀ ≤ S.gap := by
  let := h.mt
  let := h.st
  let := h.ne
  let := h.mb
  let := h.eq
  let := h.sep
  exact w.gap h.X h.n h.r hx₀ hx h.pos h.time h.short h.long h.slab h.full h.good
    h.spacing h.coarse h.step h.volume h.loss h.fill h.matchBands h.left h.right h.target

end KSVacuum.Bands
