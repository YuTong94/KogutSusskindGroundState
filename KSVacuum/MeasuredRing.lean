import KSVacuum.TerminalExperiment
import KSVacuum.BareRange

/-!
# One time, one unpinned history, two insertions, arbitrary refinements
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Weak Oscillator

variable {N L M m n : ℕ} {x c α δ t U Y : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x}

variable {d : Size N} {hx : 0 < x} {G : HeatSpectrum} {A : ℝ}
  {hδ : 0 < c*g.b/x}

abbrev unitBox (d : Size N) (hm : 1 < m) (hx : 0 < x) := mkBox d hm hx zero_le_one

def SliceTails (d : Size N) (p : Constants m q c) (g : Split m hm N x) (hx : 0 < x)
    {t : ℝ} (ht : 0 < t) : Prop :=
  let b := (unitBox d hm hx).bare
  let r := (Plan.manuscript m hm N).2
  ∀ k ∈ r.inputs, g.L ≤ k → ∀ v : Sites k,
    (b.sliceLaw ht).real (Weak.test r (r.nominal (x/N)) (field d.pos) k v) ≤
      b.spectrum.Z t * Scales.tail p.a (r.nominal (x/N) k)

structure MeasuredRing (d : Size N) (p : Constants m q c) (g : Split m hm N x)
    (hx : 0 < x) (hδ : 0 < c*g.b/x) (n : ℕ) (G : HeatSpectrum) (A : ℝ) where
  history : (unitBox d hm hx).bare.History g p n hδ
  tails : ∀ ht : 0 < (n:ℝ)*(c*g.b/x), SliceTails d p g hx ht
  gaussian : Rings (n*(c*g.b/x)) (c*g.b/x) 1 (G.logZ (n*(c*g.b/x)))
  one : OneRing d.pos (Plan.manuscript m hm N).2 (n*(c*g.b/x)) (1/2) (gaussian.half 0)
  gaussian_laws : ∀ j, GaussianSlice m hm d.pos (gaussian.P j) (gaussian.M j)
  full : ThermalChart g.pos n g.coarse p.chart x g.b 1 c (history.kept 1)
    (n*(c*g.b/x)*A + gaussian.L 0)
  half : ThermalChart g.pos n g.coarse p.chart x g.b (1/2) c (history.kept (1/2))
    (n*(c*g.b/x)*A + gaussian.half 0)

namespace MeasuredRing
variable (r : MeasuredRing d p g hx hδ n G A)

def system (hn : 0 < n) (h : TerminalSize p g n) :
    RingSystem p d.pos g n (unitBox d hm hx).spectrum G (n*(c*g.b/x)) A where
  physical := (unitBox d hm hx).rings hn hδ
  gaussian := r.gaussian
  U := (unitBox d hm hx).bare.spectrum.logZ (n*(c*g.b/x))
  full := by
    rw [((unitBox d hm hx).log_first hδ hn).1]
    exact r.history.experiment rfl h hn zero_le_one le_rfl r.full
  half := by
    rw [((unitBox d hm hx).log_first hδ hn).2]
    exact r.history.experiment rfl h hn (by norm_num) (by norm_num) r.half
  one := r.one
  obs := (unitBox d hm hx).measured hn hδ
  tails := by
    intro j k hk hl v
    have ht : 0 < (n:ℝ)*(c*g.b/x) := by positivity
    have a := r.tails ht k hk hl v
    rw [← exp_log ((unitBox d hm hx).bare.spectrum.Z_pos ht)] at a
    exact ((unitBox d hm hx).measured_bound ht hδ hn rfl j (Plan.manuscript m hm N).2
      ((Plan.manuscript m hm N).2.nominal (x/N)) k v).trans a
  gaussian_laws := r.gaussian_laws

end MeasuredRing
end KSVacuum.Physical
