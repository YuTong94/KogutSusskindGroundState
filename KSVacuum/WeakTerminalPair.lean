import KSVacuum.WeakTerminalPhysical
import KSVacuum.CoverKernelThermalAxes

/-!
# One extensive Haar normalization for both periods and all pin strengths
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Slices.ThermalPair

open Physical Mesh MicroSlice
open Weak.TerminalChart
variable {m N : ℕ} {hm : 1 < m} {θ : Oscillator.Threshold} {c x J α : ℝ}
  {p : Weak.Constants m θ c} {g : Weak.Split m hm N x} {hx : 0 < x} {hδ : 0 < c*g.b/x}
  {d : Size N} [NeZero N] {v : Mesh.MicroSlice.Parameters m c} (w : ThermalPair v d p g hx hδ J)

local notation "l₀" => θ.periods (c*g.b/x)

def actionScale := w.regular.short.C - logScale g.L l₀

theorem long_scale :
    w.regular.long.C - logScale g.L (2*l₀) = (2 : ℕ) * w.actionScale := by
  rw [actionScale,w.regular.linear,logScale_mul,Nat.cast_ofNat,mul_sub]

theorem short_physical (h : Ready p.chart x) (ha : 0 ≤ α) :
    w.regular.short.inserted α = exp ((1 : ℕ) * w.actionScale) *
      Weak.average (fun Ω => Weak.restricted
        (Weak.domain g.pos g.coarse (finRotate l₀) (Weak.TerminalChart.twist Ω) g.b x)
        (Weak.chartAction g.pos g.coarse α (c*g.b/x) x
          (actionOn g.pos w.regular.short.terminal Ω))) := by
  have ht : 0 < l₀ := lt_of_lt_of_le (by decide) (Microscopic.periods_ge θ hδ)
  rw [Nat.cast_one,one_mul]
  exact physical w.regular.short ht h ha w.brief.frame_good w.brief.recognize

theorem long_physical (h : Ready p.chart x) (ha : 0 ≤ α) :
    w.regular.long.inserted α = exp ((2 : ℕ) * w.actionScale) *
      Weak.average (fun Ω => Weak.restricted
        (Weak.domain g.pos g.coarse (finRotate (2*l₀)) (Weak.TerminalChart.twist Ω) g.b x)
        (Weak.chartAction g.pos g.coarse α (c*g.b/x) x
          (actionOn g.pos w.regular.long.terminal Ω))) := by
  have ht : 0 < l₀ := lt_of_lt_of_le (by decide) (Microscopic.periods_ge θ hδ)
  rw [← w.long_scale]
  exact physical w.regular.long (Nat.mul_pos (by decide) ht) h ha
    w.extended.frame_good w.extended.recognize

end KSVacuum.Haar.Forest.Rect.Slices.ThermalPair
