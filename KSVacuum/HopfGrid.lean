import KSVacuum.HopfBins

/-!
# Coupling uniform midpoint labels to a Haar link
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

variable {M : ℕ}

abbrev Label (M : ℕ) := Fin M × Fin M × Fin M
abbrev Input (M : ℕ) := Slice M × Slice M × Slice M

def mass (M : ℕ) := (binLaw M).prod ((binLaw M).prod (binLaw M))
def law (M : ℕ) := (sliceLaw M).prod ((sliceLaw M).prod (sliceLaw M))

instance [NeZero M] : IsProbabilityMeasure (mass M) := by unfold mass; infer_instance
instance [NeZero M] : IsProbabilityMeasure (law M) := by unfold law; infer_instance

def index (x : Input M) : Label M := (x.1.1,x.2.1.1,x.2.2.1)
def openBox (x : Input M) : Box := (spread x.1,spread x.2.1,spread x.2.2)
def center (i : Label M) : Box := (mid i.1,mid i.2.1,mid i.2.2)

def sample (x : Input M) := coords (openBox x)
def node (i : Label M) := coords (center i)

@[fun_prop] theorem continuous_index : Continuous (index (M := M)) := by unfold index; fun_prop
@[fun_prop] theorem continuous_sample : Continuous (sample (M := M)) :=
  continuous_coords.comp (by unfold openBox; fun_prop)
@[fun_prop] theorem continuous_node : Continuous (node (M := M)) := continuous_of_discreteTopology

theorem index_law [NeZero M] : MeasurePreserving index (law M) (mass M) := by
  have e : MeasurePreserving Prod.fst (sliceLaw M) (binLaw M) := measurePreserving_fst
  exact e.prod (e.prod e)

theorem sample_law [NeZero M] : MeasurePreserving sample (law M) probability := by
  have e := spread_law (M := M)
  have k : MeasurePreserving openBox (law M) volume := e.prod (e.prod e)
  exact cube_law.comp k

theorem center_close (x : Input M) : dist (openBox x) (center (index x)) ≤ 1/(M:ℝ) := by
  rw [Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff]
  exact ⟨spread_dist _,spread_dist _,spread_dist _⟩

theorem sample_chord (x : Input M) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : 1/(M:ℝ) ≤ r^2) :
    ‖reprQ (sample x)-reprQ (node (index x))‖ ≤ 18*r :=
  box_chord hr hr' ((center_close x).trans h)

theorem grid_size (M : ℕ) : Fintype.card (Label M) = M^3 := by
  simp only [Label,Fintype.card_prod,Fintype.card_fin]
  ring

theorem atom (i : Label M) : (mass M).real {i} = (1/(M:ℝ))^3 := by
  have e (k : Fin M) : (binLaw M).real {k} = 1/(M:ℝ) := by
    simp [Measure.real,binLaw]
  rcases i with ⟨i,j,k⟩
  rw [mass,← singleton_prod_singleton,← singleton_prod_singleton,
    Measure.real,Measure.prod_prod,Measure.prod_prod,ENNReal.toReal_mul,ENNReal.toReal_mul]
  change (binLaw M).real {i}*((binLaw M).real {j}*(binLaw M).real {k}) = _
  rw [e,e,e]
  ring

end KSVacuum.Quadrature.Hopf
