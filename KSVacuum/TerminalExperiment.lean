import KSVacuum.TerminalMass

/-!
# Obtaining a localized pin experiment from the bare history law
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

namespace History
variable (a : History b s p n hd)

theorem int_f : Integrable a.f (product probability (Bond s.L n)) := by
  refine (integrable_const (exp (p.K*R b.x^7))).mono' a.density.aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => by rw [norm_of_nonneg (a.range y).1]; exact (a.range y).2

theorem pinned_range (ha : 0 ≤ α) (y : Terminal s.L n) :
    a.pinned α y ∈ Set.Icc (0:ℝ) (a.f y) := by
  have h := Terminal.tilt_range s.pos s.coarse y b.hx hd ha
  exact ⟨mul_nonneg (a.range y).1 h.1,mul_le_of_le_one_right (a.range y).1 h.2⟩

theorem int_pin (ha : 0 ≤ α) : Integrable (a.pinned α) (product probability (Bond s.L n)) := by
  refine a.int_f.mono' (a.density.mul
    (Terminal.tilt_measurable s.pos s.coarse δ b.x α)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => by
    rw [norm_of_nonneg (a.pinned_range ha y).1]; exact (a.pinned_range ha y).2

theorem small_cost (e : δ = c*s.b/b.x) (h : TerminalSize p s n)
    (ha : α ≤ 1) (y : Terminal s.L n) (hy : y ∈ box _ b.x) :
    exp (-p.K*R b.x^7) ≤ a.pinned α y := by
  have k := h.cost
  rw [← e] at k
  have u := Terminal.tilt_small s.pos s.coarse s.factors.large b.hx hd ha k hy
  calc
    _ ≤ exp (-(p.K/2)*R b.x^7) * exp (-1) := by
      rw [← exp_add,exp_le_exp]
      linarith only [h.large]
    _ ≤ _ := mul_le_mul (a.lower y hy) u (exp_pos _).le (a.range y).1

def localization (e : δ = c*s.b/b.x) (h : TerminalSize p s n) (hn : 0 < n)
    (ha : 0 ≤ α) (hu : α ≤ 1) :
    Localization (Bond s.L n) a.μ (a.weight α) b.x p.D p.K (b.spectrum.logZ (n*δ))
      (log (b.inserted δ α n)) where
  good := a.good
  measurable := a.measurable
  base := a.base hn
  weight := a.value ha
  integrable := a.integrable ha
  trace := a.trace hn ha
  count := h.count
  C := a.C
  f := a.f
  g := a.pinned α
  regular_base := a.regular_mass
  regular_pin := a.regular_pin α
  int_base := a.int_f
  int_pin := a.int_pin ha
  positive y := (a.pinned_range ha y).1
  upper y := (a.range y).2
  lower := a.small_cost e h hu

def experiment (e : δ = c*s.b/b.x) (h : TerminalSize p s n) (hn : 0 < n)
    (ha : 0 ≤ α) (hu : α ≤ 1)
    (chart : ThermalChart s.pos n s.coarse p.chart b.x s.b α c (a.kept α) Y) :
    Experiment p s.pos n s.coarse b.x s.b α (b.spectrum.logZ (n*δ))
      (log (b.inserted δ α n)) Y where
  Ω := a.Ω
  μ := a.μ
  w := a.weight α
  ι := Bond s.L n
  history := a.localization e h hn ha hu
  failed := by rw [← a.base hn]; exact a.failed
  field z := Terminal.spatial s.pos (a.last z)
  measurable j v i := (Terminal.randomLinks s.pos j v i).comp a.meas
  insertion z hz := by
    rw [a.weight_agrees α hz,Terminal.tilt,Terminal.cost,← e]
  chart := by rw [← a.kept_pin] at chart; exact chart

end History
end Problem
end KSVacuum.Physical
