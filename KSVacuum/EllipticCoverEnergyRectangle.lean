import KSVacuum.EllipticCoverEnergyFeasible

/-!
# Attainment on rectangular grids with independent first lengths and periods
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {T M l : ℕ} {c B : ℝ} {g f : AxisMap k}

def periodicField (T N M : ℕ) {U : Coeff} (h : Summable U) : VectorField (Rect T N M) 2 :=
  descend (quotient T N M) (pack h)

def rectFrame (T N M : ℕ) := image (quotient T N M) axes

def rectRead (g f : AxisMap k) (Y : VectorField (Rect T N M) 2) :=
  read g f (inflate (quotient T N M) Y)

def rectAction (k : ℕ) (c : ℝ) (Y : VectorField (Rect T N M) 2) :=
  action (rectFrame T N M) k c Y

def Minimizes (g f : AxisMap k) (m l : ℕ) (c : ℝ) (a : Fin 3) (X : VectorField (Rect T N M) 2) :=
  rectRead g f X = pointPulse T m l a ∧
  ∀ Y : VectorField (Rect T N M) 2, rectRead g f Y = pointPulse T m l a →
    rectAction k c X ≤ rectAction k c Y ∧
    (rectAction k c Y ≤ rectAction k c X → EqualFaces (rectFrame T N M) k Y X)

variable [NeZero T] [NeZero N] [NeZero M] [NeZero m] [NeZero l]

theorem rectangular_minimum (h : g.Repeats m N) (q : f.Repeats l M)
    {a : Fin 3} (hc : 0 < c) {U V : Coeff} (u : Summable U) (v : Summable V)
    (r : read g f U = unitAt a) (s : elastic k c U = -pull g f V) :
    Minimizes g f m l c a (periodicField T N M u) := by
  have d := descend_read (T := T) (X := pack u) h q r
  exact ⟨d,fun Y b => descended_minimum (quotient T N M) (X := pack u) (W := pack v)
    hc s Y (b.trans d.symm)⟩

omit [NeZero N] [NeZero m] in
theorem center_period (s : Pattern n) (hb : 0 < b)
    (h : ∀ i : ℤ, s.p (i+b*m) = s.p i + N) (x : ℤ) :
    ((center s x).axis hb).Repeats m N := by
  apply Pattern.repeats
  intro i
  simp only [center,← add_assoc,h]
  ring

variable [NeZero b] (s r : Pattern n) (hb : 0 < b) (hc : 0 < c) (e : scale c ≤ B)
  (a : Fin 3) (x y : ℤ)

theorem rectangular
    (h : ∀ i : ℤ, s.p (i+b*m) = s.p i + N)
    (q : ∀ j : ℤ, r.p (j+b*l) = r.p j + M) :
    ∃ D, ∃ w : Limit (center s x) (center r y) hb hc e a D,
      Minimizes ((center s x).axis hb) ((center r y).axis hb) m l c a
        (periodicField T N M w.fieldSum) := by
  obtain ⟨D,w⟩ := centered_limit s r hb hc e a x y
  exact ⟨D,w,rectangular_minimum (center_period s hb h x) (center_period r hb q y)
    hc w.fieldSum w.multiplierSum w.constraint w.stationary⟩

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
