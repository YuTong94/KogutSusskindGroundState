import KSVacuum.TerminalBounds

/-!
# The unpinned history input at one period

The extension may retain the temporal links, intermediate times, and
auxiliary variables. Its measured projection must be the actual heat ring.
The regular terminal marginal is a single unpinned Haar density.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Weak Oscillator

variable {N L M m n : ℕ} {x c α δ t U Y : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x}

namespace Problem
open TimeRing

variable {b : Problem N m} {s : Split m b.hm N b.x} {hd : 0 < δ}

theorem path_mass (b : Problem N m) (hd : 0 < δ) (hn : 0 < n) :
    (b.pathLaw hd n).real Set.univ = b.spectrum.Z (n*δ) := by
  have k := b.sampled_formula hd (le_refl (0:ℝ)) hn
  have h (z : Paths (Config N) n) : b.weightsAt δ 0 z = 1 := by
    simp [weightsAt,times,b.weight_zero]
  simpa only [h,integral_const,smul_eq_mul,mul_one,b.inserted_zero hd hn] using k

structure History (b : Problem N m) (s : Split m b.hm N b.x)
    (p : Constants m q c) (n : ℕ) (hd : 0 < δ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [finite : IsFiniteMeasure μ]
  sample : Ω → Paths (Config N) n
  projected : MeasurePreserving sample μ (b.pathLaw hd n)
  good : Set Ω
  measurable : MeasurableSet good
  failed : μ.real goodᶜ ≤ μ.real Set.univ * (p.A*R b.x^6 * Scales.tail p.a s.b)
  last : Ω → Terminal s.L n
  meas : Measurable last
  tests : ∀ z ∈ good, ∀ j, Tested (Plan.manuscript m b.hm N).2 s.L b.x
    (field b.pos (sample z j))
  align : ∀ z ∈ good, ∀ j, ∃ u : Gauge s.L, Terminal.spatial s.pos (last z) j =
    gauge (frame s.pos u) ((Plan.manuscript m b.hm N).2.atSize (field b.pos (sample z j)) s.L)
  C : ℝ
  f : Terminal s.L n → ℝ
  density : Measurable f
  range : ∀ y, 0 ≤ f y ∧ f y ≤ exp (p.K*R b.x^7)
  lower : ∀ y ∈ box _ b.x, exp (-(p.K/2)*R b.x^7) ≤ f y
  regular : (μ.restrict good).map last = (product probability (Bond s.L n)).withDensity
    (fun y => ENNReal.ofReal (exp C * f y))

attribute [instance] History.space History.finite

namespace History
variable (a : History b s p n hd)

theorem base (hn : 0 < n) :
    a.μ.real Set.univ = exp (b.spectrum.logZ (n*δ)) := by
  have h := a.projected.map_eq
  rw [HeatSpectrum.logZ,exp_log (b.spectrum.Z_pos (by positivity)),← b.path_mass hd hn,
    ← h,Measure.real,Measure.real,Measure.map_apply a.projected.measurable MeasurableSet.univ,
    Set.preimage_univ]

def weight (α : ℝ) (z : a.Ω) := b.weightsAt δ α (a.sample z)

theorem value (ha : 0 ≤ α) (z : a.Ω) : a.weight α z ∈ Set.Icc (0:ℝ) 1 :=
  b.weights_range hd ha _

theorem integrable (ha : 0 ≤ α) : Integrable (a.weight α) a.μ :=
  (integrable_const (1:ℝ)).mono' ((b.weights_measurable δ α).comp
    a.projected.measurable).aestronglyMeasurable (Eventually.of_forall fun z =>
      by rw [norm_of_nonneg (a.value ha z).1]; exact (a.value ha z).2)

theorem trace (hn : 0 < n) (ha : 0 ≤ α) :
    (∫ z, a.weight α z ∂a.μ) = exp (log (b.inserted δ α n)) := by
  rw [exp_log (b.inserted_pos hd ha n),← b.sampled_formula hd ha hn]
  have k := integral_map (μ := a.μ) a.projected.measurable.aemeasurable
    (b.weights_measurable (l := n) δ α).aestronglyMeasurable
  rw [a.projected.map_eq] at k
  exact k.symm

theorem pin_agrees {z : a.Ω} (hz : z ∈ a.good) (j : Fin n) :
    pin b.pos b.hm (a.sample z j) = s.coarse.pin Smoothing.profile
      (Terminal.spatial s.pos (a.last z) j) := by
  obtain ⟨u,h⟩ := a.align z hz j
  rw [h,s.coarse.pin_gauge _ (isFrame s.pos u) (frame_periodic s.pos u)]
  exact s.factors.pin _ (unitary b.pos _) (a.tests z hz j)

theorem weight_agrees (α : ℝ) {z : a.Ω} (hz : z ∈ a.good) :
    a.weight α z = Terminal.tilt s.pos s.coarse δ b.x α (a.last z) := by
  change (∏ j, exp (-(α*δ) * (pin b.pos b.hm (a.sample z j) / b.x))) = _
  simp only [a.pin_agrees hz,Terminal.tilt,Terminal.cost,← exp_sum]
  congr 1
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end History
end Problem
end KSVacuum.Physical
