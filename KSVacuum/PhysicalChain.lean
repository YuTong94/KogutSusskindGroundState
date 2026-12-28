import KSVacuum.RingMeasure

/-!
# Integrating the pinned weights over intermediate Haar planes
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

def transition (ht : 0 < t) : Transition (law N) where
  k := p.density ht
  r := p.densityRoot ht
  meas := p.density_measurable ht
  nonneg _ := norm_nonneg _
  bound := p.density_range ht
  finite := p.density_integrable ht

def GoodRow (ht : 0 < t) (x : Config N) :=
  ∀ᵐ y ∂law N, (p.transition ht).k x y = p.kernel ht x y

theorem good_rows : ∀ᵐ x ∂law N, p.GoodRow ht x := p.density_agrees ht

include hd in
theorem weight_unit (ha : 0 ≤ α) (U : Config N) : p.weight δ α U ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,(p.weight_range hd ha U).2⟩

theorem chain_pair {x : Config N} (hx : p.GoodRow hd x) {B : Scalar N}
    {z : Config N → ℝ} (hz : z =ᵐ[law N] v) :
    ∫ u, (p.transition hd).k x u * (B u * z u) ∂law N =
      ⟪p.kernel hd x,onReal B v⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [real_value_at B v,hx,hz] with u k a b
  rw [a,b,Real.inner_apply,k,mul_comm]

theorem chain_action (ha : 0 ≤ α) (n : ℕ) {x y : Config N}
    (hx : p.GoodRow hd x) (hy : p.GoodRow hd y) :
    (p.transition hd).through (p.weight δ α) (n+1) x y =
      ⟪p.kernel hd x,((p.stepOp hd α)^n) (onReal (p.weight δ α) (p.kernel hd y))⟫_ℝ := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,Transition.through_succ _ (p.weight δ α).continuous.measurable
      (p.weight_unit hd ha)]
    apply p.chain_pair hd hx (v := p.kernel hd y)
    filter_upwards [hy] with u a
    rw [Transition.through_zero,← a]
    exact p.density_symm hd u y
  | succ n ih =>
    rw [pow_succ',Transition.through_succ _ (p.weight δ α).continuous.measurable
      (p.weight_unit hd ha)]
    let v := ((p.stepOp hd α)^n) (onReal (p.weight δ α) (p.kernel hd y))
    apply p.chain_pair hd hx (v := p.heatOp hd v)
    filter_upwards [p.good_rows hd,(p.heatExpansion hd 0).action v] with u h a
    exact (ih h).trans a.symm

end Problem
end KSVacuum.Physical
