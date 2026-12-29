import KSVacuum.CoverKernelCompactStage
import KSVacuum.CoverKernelCompactReference

/-!
# The one-step comparison on actual retained cube laws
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
  {κ : ℕ → Type} (p q : ∀ i, κ i → t.Edges i) (l : ℕ → ℝ)

open Bands

def stages (i : ℕ) (hi : i ≤ n) : Stage (t.level i).Links (κ i → GroupQ) :=
  t.stage target source hi (p i) (q i)

/-- For a matching triple of parent fields only the band marginals need be
compared. The source draws are independent, the target uses a single draw. -/
def Comparison : Prop :=
  ∀ (i : ℕ) (hi : i < n),
    ∀ x ∈ (t.level (i+1)).good ρ (scale (i+1)),
    ∀ y ∈ (t.level (i+1)).good ρ (scale (i+1)),
    ∀ u ∈ (t.level (i+1)).good 1 (scale (i+1)),
    u ∘ p (i+1) = x ∘ p (i+1) → u ∘ q (i+1) = y ∘ q (i+1) →
      discount (l i) • (((source.retain hi x).prod (source.retain hi y)).map
        fun r => (r.1 ∘ p i,r.2 ∘ q i)) ≤
        (target.retain hi u).map fun v => (v ∘ p i,v ∘ q i)

def descent (h : t.Comparison target source p q l) (hi : i < n) :
    (t.stages target source p q (i+1) hi).Descent
      (t.stages target source p q i hi.le) (discount (l i)) := by
  refine ⟨target.retain hi,source.retain hi,target.next hi,source.next hi,?_⟩
  intro x hx y hy u hu a
  exact h i hi x hx y hy u hu (congrArg Prod.fst a) (congrArg Prod.snd a)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
