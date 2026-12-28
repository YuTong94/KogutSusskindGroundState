import KSVacuum.FiberComparison
import KSVacuum.SpacetimeReduction

/-!
# Reduction with time-circle normalization proved from cover Hessians
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical.Microscopic
open Haar Weak Oscillator TimeRing
set_option maxRecDepth 8000

variable {N L M m n k : ℕ} {x c α δ t a B b D A J : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x} {hx : 0 < x} {hδ : 0 < c*g.b/x}
  {d : Size N}

structure FiberInput (hm : 1 < m) where
  q : Threshold
  c : ℝ
  positive : 0 < c
  p : Constants m q c
  count : 3*p.chart.C ≤ p.D
  large : 2 ≤ p.K
  J : ℝ
  nonnegative : 0 ≤ J
  a : ℝ
  B : ℝ
  b : ℝ
  D : ℝ
  A : ℝ
  volume : 0 ≤ A
  estimates : Weak.small (fun x => ∀ (hx : 0 < x) {N : ℕ} (d : Size N),
    (m:ℝ)^2*R x^2 ≤ N → ∃ (g : Split m hm N x) (hδ : 0 < c*g.b/x),
      Nonempty (FiberComparison d p g hx hδ J a B b D A))

def FiberInput.weak (w : FiberInput hm) : WeakInput hm where
  q := w.q
  c := w.c
  positive := w.positive
  p := w.p
  count := w.count
  large := w.large
  J := w.J
  nonnegative := w.nonnegative
  estimates := by
    have h := log_large (6/CircleLog.exponent w.a w.B w.b w.D)
    have l := defect_small w.a w.B w.b w.D w.A w.p.chart
    apply (w.estimates.and (h.and (l.and (mesh_ready w.q m w.positive)))).mono
    rintro x hx _ ⟨e,r,u,f⟩ _ _ d hN
    obtain ⟨g,hδ,⟨v⟩⟩ := e hx d hN
    exact ⟨g,hδ,v.assemble w.volume ((le_max_right _ _).trans r)
      (f g.b g.grid.cut.pos g.grid.cut.le).fine u⟩

end KSVacuum.Physical.Microscopic

namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Atlas Microscopic

variable {m : ℕ} {hm : 1 < m} {X : ℝ}

theorem fiber_reduction (hX : 0 < X) (hm' : 36 ≤ m) (hd : ∃ j : ℕ, m = 2^j)
    (a : FiberInput hm)
    (cpt : ∀ x₀, 0 < x₀ → x₀ ≤ X → Nonempty (CompactInput hm x₀ X)) :
    0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X) ∧
    ∃ (g : ℝ) (L : ℕ), 0 < g ∧ ∀ {N p : ℕ}, L ≤ N+p →
      ∃ (hS : 2 ≤ scale N p) (hN : N ≤ scale N p) (F : OneConversion (scale N p)),
        ∀ s : Size N, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
          FromCells s hm hX g ε (scale N p) p hS hN F :=
  spacetime_reduction hX hm' hd a.weak cpt

end KSVacuum.Physical
