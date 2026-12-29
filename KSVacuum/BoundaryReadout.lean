import KSVacuum.CompactRange

/-!
# From matching bands to the observed endpoint planes

A band may contain auxiliary coordinates in addition to the links
on one time plane. Marginalization preserves the comparison.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace KSVacuum.Bands
open Transfer Scales

variable {T B Ω : Type} [MeasurableSpace T] [MeasurableSpace B] [MeasurableSpace Ω]
  {μ : Measure Ω}

def Stage.read (X : Stage T B) {f : B → Ω} (hf : Measurable f) : Stage T Ω where
  target := X.target
  source := X.source
  left := f ∘ X.left
  right := f ∘ X.right
  ml := hf.comp X.ml
  mr := hf.comp X.mr
  regular := X.regular
  strict := X.strict
  mreg := X.mreg
  support := X.support
  support' := X.support'

theorem Stage.read_dominates {X : Stage T B} {a : ℝ≥0∞} (h : X.Dominates a)
    {f : B → Ω} (hf : Measurable f) : (X.read hf).Dominates a := by
  apply Measure.le_iff.mpr
  intro A hA
  have b := h (Prod.map f f ⁻¹' A)
  have m := (hf.prodMap hf) hA
  rw [smul_apply,Measure.map_apply X.mp m,Measure.map_apply X.mb m] at b
  rw [smul_apply,Measure.map_apply (X.read hf).mp hA,Measure.map_apply (X.read hf).mb hA]
  exact b

/-- The hierarchy of reference laws and their projections onto the fine planes. -/
structure Layout (w : Costs) (Ω : Type) [MeasurableSpace Ω] where
  T : ℕ → Type
  B : ℕ → Type
  [mt : ∀ i, MeasurableSpace (T i)]
  [st : ∀ i, StandardBorelSpace (T i)]
  [ne : ∀ i, Nonempty (T i)]
  [mb : ∀ i, MeasurableSpace (B i)]
  [eq : ∀ i, MeasurableEq (B i × B i)]
  X : ∀ i, Stage (T i) (B i)
  n : ℕ
  plane : B n → Ω
  meas : Measurable plane
  a : ℕ → ℝ
  v : ℕ → ℝ
  l : ℕ → ℝ
  spacing : ∀ i, 0 < a i
  coarse : a 0 ≤ w.cutoff
  step : ∀ i < n, 2*a (i+1) ≤ a i
  volume : ∀ i < n, 0 ≤ v i ∧ v i*(a i)^3 ≤ w.volume
  loss : ∀ i < n, l i ≤ w.C * v i * (a i^4 + tail w.c (a i))

attribute [instance] Layout.mt Layout.st Layout.ne Layout.mb Layout.eq

structure Tower (w : Costs) (Ω : Type) [MeasurableSpace Ω] extends Layout w Ω where
  fill : (X 0).Dominates (discount w.D)
  matchBands : ∀ i, i < n → (X i).Descent (X (i+1)) (discount (l i))

/-- Connection of a hierarchy to normalized heat-kernel events. -/
structure Matching (w : Costs) (r s : Rows μ) (Q : ℝ) extends Tower w Ω where
  left : ∀ A, MeasurableSet A → r.marginal A / Q ≤
    exp w.U * (X n).source.real ((plane ∘ (X n).left) ⁻¹' A)
  right : ∀ A, MeasurableSet A → s.marginal A / Q ≤
    exp w.U * (X n).source.real ((plane ∘ (X n).right) ⁻¹' A)
  target : ∀ A C, MeasurableSet A → MeasurableSet C →
    exp (-w.V) * (X n).target.real (((X n).read meas).band ⁻¹' (A ×ˢ C)) ≤ r.joint A C / Q

theorem Matching.joins {w : Costs} {r s : Rows μ} {Q : ℝ} (h : Matching w r s Q) (hq : 0 < Q) :
    r.Joins Q w.factor s := by
  have hj : (h.X h.n).Dominates (discount w.joinLoss) :=
    iterate h.X h.n h.fill h.matchBands (losses h.n w.hC w.hvol w.hc h.spacing h.coarse
      h.step h.volume h.loss)
  exact Stage.joins r s hq (Stage.read_dominates hj h.meas) h.left h.right h.target

end KSVacuum.Bands
