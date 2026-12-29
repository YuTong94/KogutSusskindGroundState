import KSVacuum.FiberComparison

/-!
# Two regular microscopic experiments and the remaining terminal comparisons
-/

noncomputable section
open Finset Real
open scoped Classical Quaternion
namespace KSVacuum.Physical.Microscopic

open Haar Weak Oscillator TimeRing

variable {m N : ℕ} {hm : 1 < m} {q : Threshold} {c x J : ℝ}
  {d : Size N} {p : Constants m q c} {g : Split m hm N x}
  {hx : 0 < x} {hδ : 0 < c*g.b/x}

/-- Outputs of the physical history estimates, before the three comparisons
to the free theory. The logarithmic scalar is exactly linear in the period. -/
structure RegularPair (d : Size N) (p : Constants m q c) (g : Split m hm N x)
    (hx : 0 < x) (hδ : 0 < c*g.b/x) (J : ℝ) where
  short : Regular d p g hx hδ (q.periods (c*g.b/x)) J
  long : Regular d p g hx hδ (2*q.periods (c*g.b/x)) J
  linear : long.C = 2*short.C
  brief : ∀ i : Fin (q.periods (c*g.b/x)), Tail d g hx hδ p i
  extended : ∀ i : Fin (2*q.periods (c*g.b/x)), Tail d g hx hδ p i

namespace RegularPair
variable (w : RegularPair d p g hx hδ J)

include w in
theorem tails : ∃ i : Fin (2*q.periods (c*g.b/x)), Tail d g hx hδ p i := by
  have h := periods_ge q hδ
  exact ⟨⟨0,by omega⟩,w.extended _⟩

structure Charts (w : RegularPair d p g hx hδ J) where
  shift : ℝ
  first : Chart w.short shift 1
  second : Chart w.long shift 1
  half : Chart w.long shift (1/2)

def comparison (h : w.Charts) : Comparison d p g hx hδ J :=
  ⟨h.shift,w.short,w.long,h.first,h.second,h.half,w.tails⟩

def fibers {a B b D A : ℝ} (u : Conversion a B b D A x)
    (first : Fixed u w.short 1 1) (second : Fixed u w.long 2 1)
    (half : Fixed u w.long 2 (1/2)) : FiberComparison d p g hx hδ J a B b D A :=
  ⟨u,w.short,w.long,first,second,half,w.tails⟩

end RegularPair

end KSVacuum.Physical.Microscopic
