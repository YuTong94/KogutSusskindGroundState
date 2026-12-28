import KSVacuum.NeumannFull

/-!
# An extensive per-step loss uniform in the pin sets
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian
variable {B : Box I} {P Q : Potential I} {G : Hessian.Grid I} {α c M C D r V : ℝ} {k : ℕ}
variable (p : I → Prop) [DecidablePred p]
variable (q : Free p → Prop) [DecidablePred q]
variable {m : I → ℝ} {d a : ℝ} {x : Pins p → ℝ} {y : Pins q → ℝ}
open ProbabilityTheory Bands
open scoped ENNReal ProbabilityTheory
variable {W : Potential I} {R : ℝ}
variable {b A : ℝ} {S T U : Set (I → ℝ)}
variable {p q} (H : Comparison p q B P Q W G α c M C R V k (A*log (1/r)) r)

def charge (α c M C R V : ℝ) (k : ℕ) :=
  4 + R * sensitivity α c M C V k + R * sensitivity α c M (C+R*M) V k

omit [DecidableEq I] [Fintype I] [DecidablePred p] [DecidablePred q] in
theorem charge_bounds (hc : 0 < c) (hM : 0 ≤ M) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 ≤ R * sensitivity α c M C V k ∧
    0 ≤ R * sensitivity α c M (C+R*M) V k ∧ 4 ≤ charge α c M C R V k := by
  have f := mul_nonneg hR (sensitivity_nonneg (α := α) (V := V) (k := k) hc hM hC)
  have g := mul_nonneg hR (sensitivity_nonneg (α := α) (V := V) (k := k) hc hM
    (add_nonneg hC (mul_nonneg hR hM)))
  exact ⟨f,g,by unfold charge; linarith⟩

include H in
theorem Comparison.price (e : Ready α c M C V k b A r) :
    cost α c M C R V k (A*log (1/r)) r (Fintype.card (Pins p)) +
      cost α c M (C+R*M) R V k (A*log (1/r)) r (Fintype.card (Pins q)) +
      loss c (thin α c M V k b) r (Fintype.card (Free q)) ≤
      charge α c M C R V k * (Fintype.card I : ℝ) *
      (r^4 + Scales.tail (c*(thin α c M V k b)^2/8) r) := by
  let h := H.target _ B.nonempty
  obtain ⟨h₁,h₂,h₃⟩ := charge_bounds (α := α) (V := V) (k := k)
    h.gap h.size H.perturb H.diameter
  have n₁ : (Fintype.card (Pins p) : ℝ) ≤ Fintype.card I :=
    Nat.cast_le.mpr (Fintype.card_subtype_le _)
  have n₂ : (Fintype.card (Pins q) : ℝ) ≤ Fintype.card I :=
    Nat.cast_le.mpr ((Fintype.card_subtype_le _).trans (Fintype.card_subtype_le _))
  have n₃ : (Fintype.card (Free q) : ℝ) ≤ Fintype.card I :=
    Nat.cast_le.mpr ((Fintype.card_subtype_le _).trans (Fintype.card_subtype_le _))
  refine Bands.chart_loss H.temp e.unit e.collar
    (C₁ := R * sensitivity α c M C V k * Fintype.card (Pins p))
    (C₂ := R * sensitivity α c M (C+R*M) V k * Fintype.card (Pins q))
    (by unfold cost Bands.collar; rw [mul_assoc])
    (by unfold cost Bands.collar; rw [mul_assoc]) (by positivity) ?_ ?_
  · apply (add_le_add (mul_le_mul_of_nonneg_left n₁ h₁)
      (mul_le_mul_of_nonneg_left n₂ h₂)).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold charge
    linarith
  unfold loss
  exact mul_le_mul_of_nonneg_right (mul_le_mul h₃ n₃ (by positivity) (by linarith))
    (exp_pos _).le

end KSVacuum.Neumann
