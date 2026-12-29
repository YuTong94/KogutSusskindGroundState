import KSVacuum.CoverKernelCompactMarginal

/-!
# The concrete source and target stages on the rectangular lattice
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open ProbabilityTheory Set
open scoped ProbabilityTheory

namespace GridRun
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β : ℝ}
  {i j : ℕ} {scale : ℕ → ℝ} {ρ : ℝ}
variable (t : GridRun X Y c B β n)
  {α A : ℝ} {G : ℕ → Entries} {scalar price price' : ℕ → ℝ}
  (target : t.HistorySteps α A 1 scale G scalar price)
  (source : t.HistorySteps α A ρ scale G scalar price')
  {κ : Type}

abbrev Edges (t : GridRun X Y c B β n) (i : ℕ) :=
  Edge (t.level i).N (t.level i).M (t.level i).T

/-- The two bands are restrictions of a common spacetime field. The two
laws differ only in their respective cutoffs along the descent. -/
def stage (hi : i ≤ n) (p q : κ → t.Edges i) :
    Bands.Stage (t.level i).Links (κ → GroupQ) where
  target := target.lawAt i
  source := source.lawAt i
  left U := U ∘ p
  right U := U ∘ q
  ml := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  mr := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  regular := (t.level i).good 1 (scale i)
  strict := (t.level i).good ρ (scale i)
  mreg := ((t.level i).good_closed 1 (scale i)).measurableSet
  support := target.supported hi
  support' := source.supported hi

theorem stage_target (p q : κ → t.Edges n) :
    (t.stage target source le_rfl p q).target =
      (t.level n).haar.restrict ((t.level n).good 1 (scale n)) :=
  target.terminal

theorem stage_source (p q : κ → t.Edges n) :
    (t.stage target source le_rfl p q).source =
      (t.level n).haar.restrict ((t.level n).good ρ (scale n)) :=
  source.terminal

variable {κ' : Type} (hi : i < n)
  (p q : κ → t.Edges (i+1)) (p' q' : κ' → t.Edges i)

theorem target_next :
    (t.stage target source hi.le p' q').target =
      target.retain hi ∘ₘ (t.stage target source hi p q).target :=
  target.next hi

theorem source_next :
    (t.stage target source hi.le p' q').source =
      source.retain hi ∘ₘ (t.stage target source hi p q).source :=
  source.next hi

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
