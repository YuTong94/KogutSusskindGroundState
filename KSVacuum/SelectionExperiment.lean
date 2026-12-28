import KSVacuum.SelectionMixture

/-!
# The energy-first experiment for arbitrary finite mixtures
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

namespace Mixed
variable (w : Mixed α E) (b : OrthonormalBasis ι ℂ E) (r : Readout ι β)

theorem spectral_mean (f : α → β → ι → ℝ) :
    (w.experiment b r).mean (fun z => f z.1.1 z.1.2 z.2) =
    w.law.mean (fun a => (w.energy b a).mean fun i => (r.law i).mean fun y => f a y i) := by
  unfold Law.mean
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [spectral_weight,mul_assoc,mul_assoc]

theorem spectral_prob (P : β → ι → Prop) :
    (w.experiment b r).prob (fun z => P z.1.2 z.2) =
      w.law.mean (fun a => (w.energy b a).mean fun i => (r.law i).prob fun y => P y i) :=
  w.spectral_mean b r (fun _ y i => if P y i then 1 else 0)

theorem spectral_ground (o : ι) :
    (w.experiment b r).prob (fun z => z.2 = o) = w.overlap (b o) := by
  rw [spectral_prob w b r (fun _ i => i = o)]
  unfold overlap
  congr 1
  funext a
  simp [Law.prob,Law.mean,energy,Law.total]

theorem bad_event (P : β → ι → Prop) {δ : ℝ}
    (h : ∀ i, (r.law i).prob (fun y => P y i) ≤ δ) :
    (w.experiment b r).prob (fun z => P z.1.2 z.2) ≤ δ := by
  rw [spectral_prob]
  exact w.law.mean_le fun a => (w.energy b a).mean_le h

end Mixed

end KSVacuum.Measurement.Selection
