import KSVacuum.CoverKernelCompactReference

/-!
# Both endpoint readouts on the finest lattice
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Physical.Microscopic
open Haar Transfer Bands TimeRing Scales

variable {Ω L S T : Type} [MeasurableSpace Ω] [MeasurableSpace L]
  [MeasurableSpace S] [MeasurableSpace T]
  {μ : Measure Ω} {ν : Measure L} {w : Costs} {e : Endpoints μ ν}

/-- Microscopic information specified at level zero in the forward ordering. -/
structure Reading (e : Endpoints μ ν) (w : Costs) (X : Stage T S) where
  plane : S → Ω
  meas : Measurable plane
  C : ℝ
  E : ℝ
  F : ℝ
  upper : E+F ≤ w.U
  lower : E+F ≤ w.V
  regular : Set L
  test : MeasurableSet regular
  partition : ν.real univ ∈ Icc (exp (C-F)) (exp (C+F))
  strict : Change X.source (ν.restrict e.regular) C E
  ordinary : Change X.target (ν.restrict regular) C E
  readStrict : ∀ᵐ y ∂X.source,
    e.left (strict.decode y) = plane (X.left y) ∧
    e.right (strict.decode y) = plane (X.right y)
  readOrdinary : ∀ᵐ y ∂X.target,
    (e.left (ordinary.decode y),e.right (ordinary.decode y)) = (X.read meas).band y

def Reading.reference (h : Tower w Ω) (r : Reading e w (h.X h.n))
    (eq : h.plane = r.plane) : GeneralReference e w where
  hierarchy := h
  C := r.C
  E := r.E
  F := r.F
  upper := r.upper
  lower := r.lower
  regular := r.regular
  meas := r.test
  partition := r.partition
  strict := r.strict
  ordinary := r.ordinary
  readStrict := by rw [eq]; exact r.readStrict
  readOrdinary := by
    filter_upwards [r.readOrdinary] with y a
    change (_,_) = (h.plane _,h.plane _)
    rw [eq]
    exact a

end KSVacuum.Physical.Microscopic
