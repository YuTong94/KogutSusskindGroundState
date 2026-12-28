import KSVacuum.SelectionCopies
import KSVacuum.MedianEnergy
import KSVacuum.EnergyCoordinates

/-!
# Unconditional minimum-median selection at the common endpoint
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

variable {α β κ ι : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {T : E →ₗ[ℂ] E} {a g B : ℝ} {S p : ℕ}

def estimate (D : Detector β) (A p : ℕ) (y : Fin (count A p) → β) : ℝ :=
  middle (count_pos A p) (D.value ∘ y)

omit [Fintype ι] in
theorem estimate_bad (D : Detector β) (A p : ℕ) {d : ℝ} (x : ι → ℝ)
    (i : ι) (h : D.Accurate (x i) d) :
    ((D.parallel x (count A p)).law i).prob
      (fun y => ¬ |estimate D A p y-x i| ≤ d) ≤ (1/2:ℝ)^count A p := by
  rw [Detector.parallel_law]
  apply le_trans _ (accurate_majority _ h _)
  apply Law.prob_mono
  exact fun _ hw hm => hw (middle_range (count_pos A p) hm)

attribute [-instance] instDecidableEqProd

def Records (κ α : Type) [Fintype κ] (B : ℝ) (S p : ℕ) :=
  Seats κ p → α × (Fin (count (total κ p) p) → Fin (bins B S))

instance {B : ℝ} {S p : ℕ} : Fintype (Records κ α B S p) :=
  by unfold Records; infer_instance

variable [Nonempty κ]

def ranked (w : κ → Mixed α E) (s : Spectrum ι T a g B) (S p : ℕ) :
    Mixed (Records κ α B S p) E :=
  output (fun i : Seats κ p => w i.1) s.basis
    ((clock B S).parallel s.energy (count (total κ p) p)) (estimate (clock B S) (total κ p) p)

theorem ground_error (w : κ → Mixed α E) (s : Spectrum ι T a g B)
    (hb : 1 ≤ B) (hs : 1 ≤ S) (hg : 2*(1/(S:ℝ)) < g)
    (good : ∃ i, 1/2 ≤ (w i).overlap (s.basis s.o)) (p : ℕ) :
    1 - (ranked w s S p).overlap (s.basis s.o) ≤ accuracy p^2/100 := by
  have h (i : ι) := clock_accurate hb hs (s.bounds i).1 (s.bounds i).2
  unfold ranked
  refine le_trans (failure_bound (fun i : Seats κ p => w i.1) s.basis _ _
    (fun i => estimate_bad _ (total κ p) p _ i (h i)) s.gap hg) ?_
  exact (add_le_add (no_good w p (s.basis.orthonormal.1 _) good) le_rfl).trans
    (overall_budget (total κ p) p)

end KSVacuum.Measurement.Selection
