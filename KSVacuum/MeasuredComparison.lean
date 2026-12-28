import KSVacuum.MeasuredReduction
import KSVacuum.MeshComparison

/-!
# Comparing the actual Haar and Gaussian rings with one shift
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

abbrev BareHistory (d : Size N) (p : Constants m q c) (g : Split m hm N x)
    (hx : 0 < x) (hδ : 0 < c*g.b/x) (n : ℕ) :=
  (unitBox d hm hx).bare.History g p n hδ

abbrev RingChart (a : BareHistory d p g hx hδ n) (A α : ℝ) :=
  ThermalChart g.pos n g.coarse p.chart x g.b α c (a.kept α)
    (n*(c*g.b/x)*A + gaussianLog d.pos hm n (c*g.b/x) α)

theorem compare_strength (a : BareHistory d p g hx hδ n)
    (hc : 0 < c) (h : TerminalSize p g n) (hn : 0 < n) (hn' : n ≤ 2*q.periods (c*g.b/x))
    (ha : 1/2 ≤ α) (hu : α ≤ 1) (hR : p.Ready x) (e : RingChart a A α) :
    let b := (unitBox d hm hx).bare
    let l := log (b.inserted (c*g.b/x) α n)
    b.spectrum.logZ (n*(c*g.b/x)) - p.B * R x^7 ≤ l ∧
      |l - (n*(c*g.b/x)*A + gaussianLog d.pos hm n (c*g.b/x) α)| ≤ 1/100 := by
  let u := a.experiment rfl h hn (by linarith : 0 ≤ α) hu e
  exact u.compare g.grid g.factors.large hx hc ha hu hn' hR

def measuredSlice (hn : 0 < n) (ht : 0 < (n:ℝ)*(c*g.b/x))
    (htail : SliceTails d p g hx ht)
    (base : (unitBox d hm hx).bare.spectrum.logZ (n*(c*g.b/x)) - p.B*R x^7 ≤
      ((unitBox d hm hx).rings hn hδ).L 0) (j : ℕ) :
    let r := (unitBox d hm hx).rings hn hδ
    PhysicalSlice m hm d.pos x (r.L 0) (r.L j) (r.P j) (r.M j) p.params where
  toObservation := (unitBox d hm hx).measured hn hδ j
  U := (unitBox d hm hx).bare.spectrum.logZ (n*(c*g.b/x))
  B := p.B*R x^7
  base := base
  ratio := le_rfl
  last := g.L
  terminal := g.grid.count.le
  a := (Plan.manuscript m hm N).2.nominal (x/N)
  tails := by
    refine ⟨g.grid.cut.mem,fun k hk _ => g.grid.spacing k hk,?_⟩
    intro k hk hl v
    have a := htail k hk hl v
    rw [← exp_log ((unitBox d hm hx).bare.spectrum.Z_pos ht)] at a
    exact ((unitBox d hm hx).measured_bound ht hδ hn rfl j (Plan.manuscript m hm N).2
      ((Plan.manuscript m hm N).2.nominal (x/N)) k v).trans a

structure MatchData (d : Size N) (p : Constants m q c) (g : Split m hm N x)
    (hx : 0 < x) (hδ : 0 < c*g.b/x) where
  shift : ℝ
  short : BareHistory d p g hx hδ (q.periods (c*g.b/x))
  long : BareHistory d p g hx hδ (2*q.periods (c*g.b/x))
  first : RingChart short shift 1
  second : RingChart long shift 1
  half : RingChart long shift (1/2)
  tails : ∀ ht : 0 < 2*q.rounded (c*g.b/x), SliceTails d p g hx ht

end KSVacuum.Physical
