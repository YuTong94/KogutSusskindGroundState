import KSVacuum.ThermalChart

/-!
# A reduction of the sampled matching proposition

The input includes regular-history and Gaussian change-of-variables
identities, one failure estimate, coercivity, and local expansion
bounds. The log trace comparison and pinned lower ratio are outputs.
-/

noncomputable section
open Real MeasureTheory
open scoped Quaternion
namespace KSVacuum.Weak
open Oscillator

variable {m N L M n : ℕ} {hm : 1 < m} {hl : 0 < L} {q : Threshold}
  {r : Plan L M} {x b α c I Y Z U : ℝ}

structure Constants (m : ℕ) (q : Threshold) (c : ℝ) where
  chart : ChartScale m
  sizes : SizeBounds chart q c
  D : ℝ
  K : ℝ
  A : ℝ
  a : ℝ
  count : 0 ≤ D
  action : 0 ≤ K
  prefactor : 0 ≤ A
  exponent : 0 < a

namespace Constants
variable (p : Constants m q c)

def B := ratioCost p.D p.K

structure Ready (p : Constants m q c) (x : ℝ) : Prop where
  chart : ChartReady p.chart q c x
  loss : LossReady p.A p.B p.a (c/m) x

theorem ready (hm : 1 < m) (hc : 0 < c) : small p.Ready := by
  apply ((chart_ready p.chart q hc).and (loss_ready p.prefactor p.B p.exponent
    (by positivity : 0 < c/m))).mono
  exact fun _ _ _ e => ⟨e.1,e.2⟩

end Constants

variable {p : Constants m q c}

def cuts {Ω : Type*} (r : Plan L M) (A : Ω → Fin n → Links) (x : ℝ) :=
  {z | ∀ j i, ‖r.period Smoothing.profile (A z j) i - 1‖ ≤ x^η}

theorem cuts_measurable {Ω : Type*} [MeasurableSpace Ω] (r : Plan L M) {A : Ω → Fin n → Links}
    (h : ∀ j, RandomLinks fun z => A z j) (x : ℝ) : MeasurableSet (cuts r A x) := by
  let : MeasurableSpace ℍ := borel _
  let : BorelSpace ℍ := ⟨rfl⟩
  have e {k : ℕ} (t : Plan k M) {f : Ω → Links} (hf : RandomLinks f) :
      RandomLinks fun z => t.reduce Smoothing.profile (f z) := by
    clear r
    induction t generalizing f with
    | done => exact hf
    | step s t ih => exact ih (hf.block s)
  unfold cuts
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (((e r (h j)).path 0 i M).sub_const 1).norm measurable_const

structure Experiment (p : Constants m q c) (hl : 0 < L) (n : ℕ) (r : Plan L M)
    (x b α U Z Y : ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [finite : IsFiniteMeasure μ]
  w : Ω → ℝ
  ι : Type
  [ft : Fintype ι]
  history : Localization ι μ w x p.D p.K U Z
  failed : μ.real history.goodᶜ ≤ exp U * (p.A*R x^6 * Scales.tail p.a b)
  field : Ω → Fin n → Links
  measurable : ∀ j, RandomLinks fun z => field z j
  insertion : ∀ z ∈ history.good, w z = exp (-(α*(c*b/x)/x *
    ∑ j, r.pin Smoothing.profile (field z j)))
  chart : ThermalChart hl n r p.chart x b α c
    (∫ z in history.good ∩ cuts r field x, w z ∂μ) Y

attribute [instance] Experiment.meas Experiment.finite Experiment.ft

theorem Experiment.compare (e : Experiment p hl n r x b α U Z Y)
    (g : GridAt m hm N x b L) (hr : r.Large) (hx : 0 < x) (hc : 0 < c)
    (ha : 1/2 ≤ α) (ha' : α ≤ 1) (hn : n ≤ 2*q.periods (c*b/x)) (h : p.Ready x) :
    U - p.B * R x^7 ≤ Z ∧ |Z - Y| ≤ 1/100 := by
  let S := cuts r e.field x
  have hmS : MeasurableSet S := cuts_measurable _ e.measurable _
  have hs (z) (hz : z ∈ e.history.good) (hn : z ∉ S) : e.w z ≤ Scales.tail (c*b/x) x := by
    rw [e.insertion z hz]
    change ¬ ∀ j i, ‖r.period Smoothing.profile (e.field z j) i - 1‖ ≤ x^η at hn
    push Not at hn
    obtain ⟨j,i,hj⟩ := hn
    have := g.cut.pos
    exact discard r hx (by positivity) ha j i hj.le
  have hbx := g.cut.le.trans (div_le_self hx.le (one_le_pow₀ h.chart.fit.ge))
  obtain ⟨a,b⟩ := localized e.history hx h.chart.upper p.prefactor p.exponent p.count p.action
    g.cut.pos hbx (mesh_lower g hx hc) h.loss e.failed hmS hs
  refine ⟨a,e.chart.compare g hr hx hc ha ha' hn p.sizes h.chart b ?_⟩
  rw [← e.history.trace]
  exact setIntegral_le_integral e.history.integrable
    (Filter.Eventually.of_forall fun z => (e.history.weight z).1)

end KSVacuum.Weak
