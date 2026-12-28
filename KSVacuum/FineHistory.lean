import KSVacuum.FineTests
import KSVacuum.RestrictedAction

/-!
# From a microscopic effective-action bound to a retained history

The underlying probability space, spatial fields and time subdivision
are fixed here. Additional regularity tests and the coarsened time links
are parameters of the short-scale analysis.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Weak Oscillator TimeRing
set_option maxHeartbeats 160000

variable {N L M m n k : ℕ} {x c α δ t : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x}

namespace Microscopic

variable (d : Size N) (g : Split m hm N x) (hx : 0 < x)
  (hδ : 0 < c*g.b/x) (hn : 2 ≤ n)
local notation "R₀" => Sigma.snd (Plan.manuscript m hm N)
local notation "H₀" => Problem.bare (unitBox d hm hx)

variable (n : ℕ)


def endpoint (V : SampleSpace g n → Paths (Gauge g.L) n) (z : SampleSpace g n) :=
  Terminal.last d.pos R₀ z.1 (V z)

structure Regular (d : Size N) (p : Constants m q c) (g : Split m hm N x)
    (hx : 0 < x) (hδ : 0 < c*g.b/x) (n : ℕ) (J : ℝ) where
  V : SampleSpace g n → Paths (Gauge g.L) n
  measurable : Measurable V
  other : Set (SampleSpace g n)
  tests : MeasurableSet other
  loss : (measure d g hx hδ n).real (other ∩ passes d g n)ᶜ ≤
    (measure d g hx hδ n).real Set.univ * (p.A*R x^6 * Scales.tail p.a g.b)
  C : ℝ
  terminal : RestrictedAction (Bond g.L n) x (J * Fintype.card (Bond g.L n))
  formula : ((measure d g hx hδ n).restrict (other ∩ passes d g n)).map (endpoint d g n V) =
    terminal.law C

variable {d g hx hδ n} {J : ℝ}

theorem endpoint_meas {V : SampleSpace g n → Paths (Gauge g.L) n} (h : Measurable V) :
    Measurable (endpoint d g n V) :=
  (Terminal.last_meas d.pos R₀).comp (measurable_fst.prodMk h)

theorem aligned (V : SampleSpace g n → Paths (Gauge g.L) n) (z : SampleSpace g n)
    (j : Fin n) : ∃ u : Gauge g.L, Terminal.spatial g.pos (endpoint d g n V z) j =
      gauge (Physical.frame g.pos u) ((R₀).atSize (field d.pos (z.1 j)) g.L) := by
  refine ⟨1,?_⟩
  rw [endpoint,Terminal.last_field d.pos R₀ g.pos g.grid.cut.mem]
  funext v i
  simp [gauge,twist,Physical.frame]

namespace Regular
variable (u : Regular d p g hx hδ n J)

def history (hn : 2 ≤ n) (hj : J * Fintype.card (Bond g.L n) ≤ p.K/2 * R x^7)
    (hr : 0 ≤ R x) : BareHistory d p g hx hδ n where
  Ω := SampleSpace g n
  space := inferInstance
  μ := measure d g hx hδ n
  finite := finite d g hx hδ hn
  sample := Prod.fst
  projected := retained_law d g hx hδ hn
  good := u.other ∩ passes d g n
  measurable := u.tests.inter (passes_measurable d g)
  failed := u.loss
  last := endpoint d g n u.V
  meas := endpoint_meas u.measurable
  tests _ h j := passes_tested d g h.2 j
  align z _ j := aligned u.V z j
  C := u.C
  f := u.terminal.density
  density := u.terminal.meas
  range y := by
    refine ⟨(u.terminal.bounds y).1,(u.terminal.bounds y).2.trans (exp_le_exp.mpr ?_)⟩
    change _ ≤ p.K * R x^7
    linarith only [hj,mul_nonneg p.action (pow_nonneg hr 7)]
  lower y h := by
    apply le_trans _ (u.terminal.local_lower h)
    apply exp_le_exp.mpr
    change -(p.K/2)*R x^7 ≤ _
    linarith only [hj]
  regular := u.formula.trans (u.terminal.law_eq u.C)

end Regular
end Microscopic
end KSVacuum.Physical
