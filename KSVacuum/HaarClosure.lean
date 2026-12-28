import KSVacuum.HaarFrame

/-!
# One temporal closure and no extra factor in the measure, §6

Write the root links as an open chain of length n and a final link.
Successive frame changes make every open-chain root link the identity.
After integrating out the chain, the closure and the other re-framed
links have the original product of Haar probabilities.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar

variable {G : Type*} [Group G] {n : ℕ}

abbrev Chain (G : Type*) (n : ℕ) := (Fin n → G) × G

def transport (y : Fin n → G) : ℕ → G
  | 0 => 1
  | j+1 => if h : j < n then transport y j * y ⟨j,h⟩ else transport y j

def seam (p : Chain G n) := transport p.1 n * p.2

theorem open_root (p : Chain G n) (i : Fin n) :
    transport p.1 i * p.1 i * (transport p.1 (i.val+1))⁻¹ = 1 := by
  rw [transport,dite_eq_left i.isLt]
  exact mul_inv_cancel _

theorem last_root (p : Chain G n) :
    transport p.1 n * p.2 * (transport p.1 0)⁻¹ = seam p := by
  simp [seam,transport]

variable [MeasurableSpace G] [MeasurableMul₂ G]

theorem transport_measurable (n j : ℕ) :
    Measurable (fun y : Fin n → G => transport y j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    by_cases h : j < n
    · simp only [transport,h,↓reduceDIte]
      exact ih.mul (measurable_pi_apply _)
    · simpa only [transport,h,↓reduceDIte] using ih

variable (ν : Measure G) [IsProbabilityMeasure ν] [IsMulLeftInvariant ν]

abbrev chainLaw (ν : Measure G) (n : ℕ) := (product ν (Fin n)).prod ν

theorem seam_law (n : ℕ) : MeasurePreserving seam (chainLaw ν n) ν :=
  closure ν (transport_measurable n n)

variable [MeasurableInv G] [IsMulRightInvariant ν] {ι : Type*} [Fintype ι]

/-- Arbitrary measurable frame choices based on the root links are
allowed on either end of each other link. -/
theorem joint_law {g h : Chain G n → ι → G} (hg : Measurable g) (hh : Measurable h) :
    MeasurePreserving
      (fun p : Chain G n × (ι → G) => (seam p.1, reframe (g p.1) (h p.1) p.2))
      ((chainLaw ν n).prod (product ν ι)) (ν.prod (product ν ι)) :=
  ((seam_law ν n).prod (MeasurePreserving.id _)).comp (dependent_frames ν hg hh)

theorem integrate_closure {s t : ι → ℕ} {F : G × (ι → G) → ENNReal} (hF : Measurable F) :
    (∫⁻ p : Chain G n × (ι → G), F (seam p.1, reframe
      (fun i => transport p.1.1 (s i)) (fun i => transport p.1.1 (t i)) p.2)
        ∂((chainLaw ν n).prod (product ν ι))) =
      ∫⁻ u, F u ∂(ν.prod (product ν ι)) := by
  have h (f : ι → ℕ) : Measurable (fun y : Chain G n => fun i => transport y.1 (f i)) :=
    Measurable.of_eval (fun i => (transport_measurable n (f i)).comp measurable_fst)
  exact (joint_law ν (h s) (h t)).lintegral_comp hF

end KSVacuum.Haar
