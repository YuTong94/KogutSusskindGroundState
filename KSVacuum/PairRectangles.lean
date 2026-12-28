import KSVacuum.PairLaw

/-!
# The rectangle and marginal laws in terms of physical heat rows
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Physical
open Haar Transfer Bands TimeRing

variable {N m n k : ℕ} {x x₀ X δ t A : ℝ} {hm : 1 < m} {w : Costs}

namespace Problem
variable (p : Problem N m) (ht : 0 < t)

theorem pair_rectangle (A B : Set (Config N)) :
    (p.pairLaw ht).real (A ×ˢ B) = (p.rawRows ht).joint A B := by
  have hn : ∀ᵐ z ∂((law N).prod (law N)).restrict (A ×ˢ B), 0 ≤ p.squareWeight ht z :=
    ae_of_all _ fun _ => sq_nonneg _
  rw [Measure.real,pairLaw,withDensity_apply',
    ← ofReal_integral_eq_lintegral_ofReal (p.square_int ht).integrableOn.integrable hn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),
    setIntegral_prod _ (p.square_int ht).integrableOn,Rows.joint]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (p.density_agrees ht)] with x e
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae e] with y a
  exact congrArg (fun r => r^2) a

def edgeLaw := (p.pairLaw ht).map Prod.fst

instance edge_finite : IsFiniteMeasure (p.edgeLaw ht) := by
  unfold edgeLaw
  infer_instance

theorem edge_apply {A : Set (Config N)} (hA : MeasurableSet A) :
    (p.edgeLaw ht).real A = ∫ x in A, ‖p.kernel ht x‖^2 ∂law N := by
  have m : MeasurePreserving Prod.fst (p.pairLaw ht) (p.edgeLaw ht) := ⟨measurable_fst,rfl⟩
  rw [← m.measureReal_preimage hA.nullMeasurableSet,
    show Prod.fst ⁻¹' A = A ×ˢ (univ : Set (Config N)) by ext; simp,
    p.pair_rectangle,Rows.joint]
  simp only [setIntegral_univ,Expansion.mass]
  rfl

theorem edge_preserving {i j : Fin 2} (h : i ≠ j) :
    MeasurePreserving (fun z => z i) (p.pathLaw ht 2) (p.edgeLaw ht) :=
  (show MeasurePreserving Prod.fst (p.pairLaw ht) (p.edgeLaw ht)
    from ⟨measurable_fst,rfl⟩).comp (p.pair_preserving ht h)

end Problem
end KSVacuum.Physical
