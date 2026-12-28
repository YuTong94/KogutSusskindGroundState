import KSVacuum.TensorReplacement

/-!
# Local operator errors accumulate linearly even on entangled inputs
-/

noncomputable section
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Tensor
open Haar Initialization

variable {ι β : Type} [Fintype ι] [Fintype β]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable [DecidableEq ι] (F G : ι → LocalMapFor μ β)

def hybrid (s : Finset ι) (i : ι) := if i ∈ s then G i else F i

theorem accumulated {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ i x, ‖F i x - G i x‖ ≤ δ*‖x‖)
    (v : EuclideanSpace ℂ (ι → β)) :
    ‖assemble F v - assemble G v‖ ≤ Fintype.card ι * δ * ‖v‖ := by
  suffices h : ∀ s : Finset ι, ‖assemble F v - assemble (hybrid F G s) v‖ ≤
      s.card * δ * ‖v‖ by
    simpa [show hybrid F G univ = G by ext i; simp [hybrid]] using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [show hybrid F G ∅ = F by ext i; simp [hybrid]]
  | @insert i s hi ih =>
    have k (j) (hj : j ≠ i) : hybrid F G s j = hybrid F G (insert i s) j := by
      simp [hybrid,hj]
    have p (x) : ‖hybrid F G s i x - hybrid F G (insert i s) i x‖ ≤ δ*‖x‖ := by
      simpa [hybrid,hi] using h i x
    apply (norm_sub_le_norm_sub_add_norm_sub _ (assemble (hybrid F G s) v) _).trans
    apply (add_le_add ih (replace_at i v h0 k p)).trans_eq
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    ring

theorem assemble_dist (v w : EuclideanSpace ℂ (ι → β)) :
    ‖assemble F v - assemble F w‖ = ‖v-w‖ := by
  rw [← assemble_norm F (v-w)]
  simp only [assemble,PiLp.sub_apply,sub_smul,sum_sub_distrib]

end KSVacuum.Physical.Tensor
