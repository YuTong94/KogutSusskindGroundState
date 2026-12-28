import KSVacuum.SelectionFailure
import KSVacuum.SelectionRepetitions

/-!
# Good copies suffice in a list of arbitrary normalized warm outputs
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

instance (p : ℕ) : NeZero (copies p) := ⟨by unfold copies; omega⟩

abbrev Seats (κ : Type) (p : ℕ) := κ × Fin (copies p)

def total (κ : Type) [Fintype κ] (p : ℕ) := Fintype.card (Seats κ p)

theorem total_eq (κ : Type) [Fintype κ] (p : ℕ) :
    total κ p = Fintype.card κ * copies p := by simp [total,Seats]

theorem Mixed.interval (w : Mixed α E) {v : E} (hv : ‖v‖ = 1) :
    0 ≤ w.overlap v ∧ w.overlap v ≤ 1 :=
  ⟨w.law.le_mean fun _ => sq_nonneg _,w.law.mean_le fun i => overlap_le hv (w.unit i)⟩

theorem no_good (w : κ → Mixed α E) (p : ℕ) {v : E} (hv : ‖v‖ = 1)
    (good : ∃ i, 1/2 ≤ (w i).overlap v) :
    (∏ i : Seats κ p, (1-(w i.1).overlap v)) ≤ (1/2:ℝ)^copies p := by
  obtain ⟨k,hk⟩ := good
  let f := fun i => (1-(w i).overlap v)^copies p
  have h0 (i : κ) := sub_nonneg.mpr ((w i).interval hv).2
  have h1 (i : κ) : f i ≤ 1 := pow_le_one₀ (h0 i)
    (sub_le_self _ ((w i).interval hv).1)
  rw [Fintype.prod_prod_type]
  simp only [prod_const,card_univ,Fintype.card_fin]
  change (∏ i, f i) ≤ _
  rw [← mul_prod_erase univ f (mem_univ k)]
  have h : (∏ i ∈ univ.erase k, f i) ≤ 1 :=
    (prod_le_prod₀ (g := fun _ => (1:ℝ)) (f := f) (s := univ.erase k) (fun i _ => pow_nonneg (h0 i) _) (fun i _ => h1 i)).trans_eq (by simp)
  exact (mul_le_of_le_one_right (pow_nonneg (h0 k) _) h).trans
    (pow_le_pow_left₀ (h0 k) (by linarith) _)

end KSVacuum.Measurement.Selection
