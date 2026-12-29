import KSVacuum.CoverKernelCompactDescent
import KSVacuum.CoverKernelCompactTemplate
import KSVacuum.RootedJetGridGeometric

/-!
# Constructing a reference tower from the finite rectangular history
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
open Physical.Microscopic Scales

variable [∀ i, Fintype (κ i)] {w : Costs}

def build (start : 0 < scale 0) (cut : scale n ≤ w.cutoff)
    (vol : ∀ i, ∀ _ : i < n, (t.level (i+1)).sites * scale (i+1)^3 ≤ w.volume)
    (loss : ∀ i, ∀ _ : i < n, l i ≤ w.C * (t.level (i+1)).sites *
      (scale (i+1)^4 + Scales.tail w.c (scale (i+1))))
    (fill : (t.stages target source p q n le_rfl).Dominates (discount w.D))
    (h : t.Comparison target source p q l) :
    Template (T := fun i => (t.level i).Links) (D := fun i => κ i → GroupQ)
      w (t.stages target source p q) where
  z := scale
  v i := (t.level (i+1)).sites
  l := l
  spacing _ := t.positive target.spacing start
  coarse := cut
  step _ := t.twice target.spacing start
  volume i e := ⟨(t.level (i+1)).sites_pos.le,vol i e⟩
  loss := loss
  fill := fill
  matching _ hi := t.descent target source p q l h hi

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
