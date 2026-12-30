import KSVacuum.WeakTerminalIntegral
import KSVacuum.MicroMatch

/-!
# The physical insertion in angular coordinates
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

variable {m N : ℕ} {hm : 1 < m} {θ : Oscillator.Threshold} {c x J α : ℝ}
  {p : Constants m θ c} {g : Split m hm N x} {hx : 0 < x} {hδ : 0 < c*g.b/x} {d : Size N}

/-- In the short history the logarithmic normalization is C minus one
Haar constant per free link. It remains independent of the pin strength. -/
theorem physical (u : Microscopic.Regular d p g hx hδ n J) (ht : 0 < n)
    (h : Ready p.chart x) (ha : 0 ≤ α)
    (fg : ∀ U f, act g.pos U f ∈ u.terminal.good ↔ U ∈ u.terminal.good)
    (recog : Recognized g.pos u.terminal g.b) :
    u.inserted α = exp (u.C - logScale g.L n) *
      average (fun Ω => restricted (domain g.pos g.coarse (finRotate n) (twist Ω) g.b x)
        (chartAction g.pos g.coarse α (c*g.b/x) x (actionOn g.pos u.terminal Ω))) := by
  obtain ⟨d₀,h₀,s,t,a⟩ := h
  have q := integrated g.pos ht g.coarse u.terminal fg recog hx hδ ha h₀ s
    (fun Ω => domain_cube g.pos g.coarse g.factors.large g.grid hx a p.chart t Ω)
  unfold passes at q
  rw [Microscopic.Regular.inserted,q,← mul_assoc,← exp_add,sub_eq_add_neg]

theorem logScale_mul (L k n : ℕ) : logScale L (k*n) = k * logScale L n := by
  rw [logScale,logScale,Nat.cast_mul]
  ring

end KSVacuum.Weak.TerminalChart
