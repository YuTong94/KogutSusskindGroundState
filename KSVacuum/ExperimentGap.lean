import KSVacuum.SampledTrace
import KSVacuum.WeakUniform
import KSVacuum.TerminalPin

/-!
# From regular histories to a uniform spectral estimate in the large-count regime

The grid and both plans are determined before the spectral and measure
inputs are supplied. One common shift must work at both time lengths.
-/

noncomputable section
open Real MeasureTheory
namespace KSVacuum.Weak
open Oscillator

variable {m N n : ℕ} {hm : 1 < m} {hn : 0 < N} {q : Threshold}
  {x c t A : ℝ} {S G : HeatSpectrum}

def Constants.params (p : Constants m q c) : Parameters := ⟨p.a,p.exponent,m,p.B⟩

structure Split (m : ℕ) (hm : 1 < m) (N : ℕ) (x : ℝ) where
  L : ℕ
  b : ℝ
  pos : 0 < L
  grid : GridAt m hm N x b L
  fine : Plan N L
  coarse : Plan L (Plan.manuscript m hm N).1
  factors : Factors (Plan.manuscript m hm N).2 fine coarse x (m^2)

theorem split_exists (hm : 1 < m) (hm' : 36 ≤ m) (p : Parameters) :
    small (fun x => ∀ {N : ℕ}, (m:ℝ)^2 * R x^2 ≤ N → Nonempty (Split m hm N x)) := by
  apply ((control hm p).and (log_large 9)).mono
  rintro x hx _ ⟨h,h₀⟩ N hN
  have hr : 8 < R x := by linarith [le_max_right (1:ℝ) 9]
  obtain ⟨L,b,g⟩ := grid_exists hm hx hr hN
  have hR : 0 < R x := by linarith
  have hn : 0 < N := by exact_mod_cast (by positivity : (0:ℝ) < m^2*R x^2).trans_le hN
  obtain ⟨f,t,s⟩ := factor_exists (Plan.manuscript_large m hm hm' N)
    (manuscript_pos hm hn) (Plan.manuscript_cost m hm N).1 hx h.tests g.cut.mem
  have hl : (0:ℝ) < L := by nlinarith [g.counts]
  exact ⟨⟨L,b,by exact_mod_cast hl,g,f,t,s⟩⟩

variable {p : Constants m q c} {g : Split m hm N x}

structure RingSystem (p : Constants m q c) (hn : 0 < N) (g : Split m hm N x)
    (n : ℕ) (S G : HeatSpectrum) (t A : ℝ) where
  physical : Rings t (c*g.b/x) 1 (S.logZ t)
  gaussian : Rings t (c*g.b/x) 1 (G.logZ t)
  U : ℝ
  full : Experiment p g.pos n g.coarse x g.b 1 U (physical.L 0) (t*A + gaussian.L 0)
  half : Experiment p g.pos n g.coarse x g.b (1/2) U (physical.half 0) (t*A + gaussian.half 0)
  one : OneRing hn (Plan.manuscript m hm N).2 t (1/2) (gaussian.half 0)
  obs : ∀ j, Observation m hm hn x (physical.L j) (physical.P j) (physical.M j)
  tails : ∀ j k, k ∈ (Plan.manuscript m hm N).2.inputs → g.L ≤ k → ∀ v : Sites k,
    let r := (Plan.manuscript m hm N).2
    (obs j).μ.real (test r (r.nominal (x/N)) (obs j).A k v) ≤
      exp U * Scales.tail p.a (r.nominal (x/N) k)
  gaussian_laws : ∀ j, GaussianSlice m hm hn (gaussian.P j) (gaussian.M j)

def RingSystem.inputs (e : RingSystem p hn g n S G t A) (hx : 0 < x) (hc : 0 < c)
    (h : p.Ready x) (hn' : n ≤ 2*q.periods (c*g.b/x)) :
    Inputs m hm hn S G x t (c*g.b/x) A p.params := by
  have full := e.full.compare g.grid g.factors.large hx hc (by norm_num) le_rfl hn' h
  have half := e.half.compare g.grid g.factors.large hx hc le_rfl (by norm_num) hn' h
  exact {
    physical := e.physical
    gaussian := e.gaussian
    full := full.2
    half := by linarith [(abs_le.mp half.2).2]
    one := e.one
    physical_laws := fun j => {
      toObservation := e.obs j
      U := e.U
      B := p.B * R x^7
      base := full.1
      ratio := le_rfl
      last := g.L
      terminal := g.grid.count.le
      a := (Plan.manuscript m hm N).2.nominal (x/N)
      tails := ⟨g.grid.cut.mem,fun k hk _ => g.grid.spacing k hk,e.tails j⟩ }
    gaussian_laws := e.gaussian_laws }

structure Evidence (p : Constants m q c) (hn : 0 < N) (g : Split m hm N x)
    (S : HeatSpectrum) where
  G : HeatSpectrum
  E : Type
  [group : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  modes : Reference E hn (Plan.manuscript m hm N).2 1 G
  shift : ℝ
  first : RingSystem p hn g (q.periods (c*g.b/x)) S G (q.rounded (c*g.b/x)) shift
  second : RingSystem p hn g (2*q.periods (c*g.b/x)) S G (2*q.rounded (c*g.b/x)) shift

def Evidence.sample (e : Evidence p hn g S) (hx : 0 < x) (hc : 0 < c) (h : p.Ready x) :
    Sample m hm hn p.params q c x S where
  b := g.b
  pos := g.grid.cut.pos
  upper := g.grid.cut.le
  G := e.G
  E := e.E
  group := e.group
  inner := e.inner
  modes := e.modes
  shift := e.shift
  first := e.first.inputs hx hc h (by omega)
  second := e.second.inputs hx hc h le_rfl

theorem from_experiments (hm : 1 < m) (hm' : 36 ≤ m) (p : Constants m q c) (hc : 0 < c) :
    small (fun x => ∀ {N : ℕ} (hn : 0 < N) (g : Split m hm N x) (S : HeatSpectrum),
      Evidence p hn g S → gapBound q ≤ S.gap) := by
  apply ((uniform hm hm' p.params q hc).and (p.ready hm hc)).mono
  rintro x hx _ ⟨h₁,h₂⟩ N hn g S e
  exact h₁ hn S (e.sample hx hc h₂)

end KSVacuum.Weak
