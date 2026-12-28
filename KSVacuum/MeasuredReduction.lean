import KSVacuum.MeasuredRing
import KSVacuum.BareReduction

/-!
# Reduction with the physical heat ring, its exact slice law and a
single terminal density at each time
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

structure Paired (d : Size N) (p : Constants m q c) (g : Split m hm N x)
    (hx : 0 < x) (hδ : 0 < c*g.b/x) where
  G : HeatSpectrum
  E : Type
  [group : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  modes : Reference E d.pos (Plan.manuscript m hm N).2 1 G
  shift : ℝ
  first : MeasuredRing d p g hx hδ (q.periods (c*g.b/x)) G shift
  second : MeasuredRing d p g hx hδ (2*q.periods (c*g.b/x)) G shift

def Paired.evidence (a : Paired d p g hx hδ)
    (h : ∀ {n : ℕ}, n ≤ 2*q.periods (c*g.b/x) → TerminalSize p g n) :
    Weak.Evidence p d.pos g (unitBox d hm hx).spectrum where
  G := a.G
  E := a.E
  group := a.group
  inner := a.inner
  modes := a.modes
  shift := a.shift
  first := a.first.system (q.allowed hδ).1 (h (by omega))
  second := by
    have k := a.second.system (Nat.mul_pos (by decide) (q.allowed hδ).1) (h le_rfl)
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at k
    exact k

structure PathHistories (hm : 1 < m) where
  q : Threshold
  c : ℝ
  positive : 0 < c
  p : Constants m q c
  count : 3*p.chart.C ≤ p.D
  large : 2 ≤ p.K
  histories : small (fun x => ∀ (hx : 0 < x) {N : ℕ} (d : Size N),
    (m:ℝ)^2*R x^2 ≤ N → ∃ (g : Split m hm N x) (hδ : 0 < c*g.b/x),
      Nonempty (Paired d p g hx hδ))

def PathHistories.data (a : PathHistories hm) : HistoryData hm where
  q := a.q
  c := a.c
  positive := a.positive
  p := a.p
  histories := by
    apply (a.histories.and (terminal_size a.positive a.count a.large hm)).mono
    rintro x _ _ ⟨b,h⟩ hx N d hn
    obtain ⟨g,hδ,⟨q⟩⟩ := b hx d hn
    exact ⟨g,⟨q.evidence (h g)⟩⟩

open Ramp Poly Tensor Simulation Initialization Atlas
set_option maxRecDepth 8000

variable {X C r : ℝ} {h : LinkBox r}

theorem measured_reduction (hX : 0 < X) (hm' : 36 ≤ m) (hd : ∃ j : ℕ, m = 2^j)
    (hC : 30000 ≤ C) (u : SmoothCharts h hm C) (a : PathHistories hm)
    (cpt : ∀ x₀, 0 < x₀ → x₀ ≤ X → Nonempty (BareCompact hm x₀ X)) :
    0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X) ∧
    ∃ (g : ℝ) (L : ℕ), 0 < g ∧ ∀ {N p : ℕ}, L ≤ N+p →
      ∃ (hS : 2 ≤ scale N p) (hN : N ≤ scale N p) (F : OneConversion (scale N p)),
        ∀ s : Size N, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
          FromCells s hm hX g ε (scale N p) p hS hN F :=
  bare_reduction hX hm' hd hC u a.data cpt

end KSVacuum.Physical
