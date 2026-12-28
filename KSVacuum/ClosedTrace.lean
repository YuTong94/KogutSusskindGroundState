import KSVacuum.PhysicalChain

/-!
# Exactly normalized rings with a marked slice

The reference measure is the unweighted product of the heat kernels,
including the final transition back to the first configuration.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

open TimeRing
variable {α : ℝ} {l : ℕ}

def pathLaw (hd : 0 < δ) (l : ℕ) := (p.transition hd).closed l

instance pathLaw_finite (l : ℕ) : IsFiniteMeasure (p.pathLaw hd l) := by
  unfold pathLaw
  infer_instance

def weightsAt (δ α : ℝ) (z : Paths (Config N) l) := times (p.weight δ α) z

theorem test_marked (α : ℝ) (l : ℕ) (f : Scalar N) : p.markedAt δ α l f =
    (p.heatExpansion hd 0).test ((p.stepOp hd α)^l.pred * onReal (p.weight δ α * f)) := by
  apply (p.marked_series hd α l f).unique
  have h := (p.heatExpansion hd 0).test_sum ((p.stepOp hd α)^l.pred * onReal (p.weight δ α * f))
  rw [p.heat_decay] at h
  exact h

theorem test_succ (ha : 0 ≤ α) (n : ℕ) (f : Scalar N) :
    p.markedAt δ α (n+1) f =
      ∫ x, (p.weight δ α x * f x) * (p.transition hd).through (p.weight δ α) n x x ∂law N := by
  rw [p.test_marked hd,Nat.pred_succ]
  cases n with
  | zero =>
    rw [pow_zero,one_mul,p.test_multiplier]
    simp only [mul_apply,Transition.through_zero]
    rfl
  | succ n =>
    let Y := (p.stepOp hd α)^n * onReal (p.weight δ α)
    have a : (p.stepOp hd α)^(n+1) = Y * p.heatOp hd := by
      rw [pow_succ]
      exact (mul_assoc _ _ _).symm
    rw [a,p.density_test]
    apply integral_congr_ae
    filter_upwards [p.good_rows hd] with x hx
    rw [mul_apply,p.chain_action hd ha _ hx hx]
    rfl

theorem marked_formula (ha : 0 ≤ α) (f : Scalar N) (i : Fin l) :
    ∫ z, p.weightsAt δ α z * f (z i) ∂p.pathLaw hd l = p.markedAt δ α l f := by
  cases l with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [p.test_succ hd ha]
    exact ((p.transition hd).stationary (p.weight δ α) f i).trans
      ((p.transition hd).close_integral (p.weight δ α).continuous.measurable f.continuous.measurable
        (p.weight_unit hd ha) f.norm_coe_le_norm n)

theorem sampled_formula (ha : 0 ≤ α) (hl : 0 < l) :
    ∫ z, p.weightsAt δ α z ∂p.pathLaw hd l = p.inserted δ α l := by
  have h := p.marked_formula hd ha 1 (⟨0,hl⟩ : Fin l)
  simpa only [one_apply,mul_one,markedAt,inserted,Insertion.sample] using h

theorem weights_measurable (δ α : ℝ) :
    Measurable (fun z : Paths (Config N) l => p.weightsAt δ α z) :=
  times_meas (p.weight δ α).continuous.measurable

include hd in
theorem weights_range (ha : 0 ≤ α) (z : Paths (Config N) l) :
    p.weightsAt δ α z ∈ Set.Icc (0:ℝ) 1 :=
  times_bound (p.weight_unit hd ha) _

theorem weights_integrable (ha : 0 ≤ α) (l : ℕ) :
    Integrable (p.weightsAt δ α) (p.pathLaw hd l) := by
  refine (integrable_const (1:ℝ)).mono' (p.weights_measurable _ _).aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (p.weights_range hd ha z).1]
    exact (p.weights_range hd ha z).2

end Problem
end KSVacuum.Physical
