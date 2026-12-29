import KSVacuum.MicroHeatWeight
import KSVacuum.MicroHeatIncidence

/-!
# Conditional oscillation of the magnetic weights and exponential exit cost
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
include ha hc

theorem weight_oscillation {N M : ℕ} [NeZero N] [NeZero M]
    (m : ℕ) (P Q : SpatialEdge N M → GroupQ) :
    Survival.Oscillation (exp (16*c/a))
      (fun Z : Walk (SpatialEdge N M) m => weight a c spatialPotential P Q Z) := by
  intro i X Y e
  let v := fun (Z : Walk (SpatialEdge N M) m) (j : Fin m) =>
    spatialPotential (fun k => Z k j)
  have b (j : Fin m) : v Y j ≤ v X j + 16 := by
    have h := spatialPotential_oscillation (P := fun k => Y k j) (Q := fun k => X k j)
      i (fun k p => congrFun (e k p).symm j)
    exact sub_le_iff_le_add'.mp (abs_le.mp h).2
  have h := sum_le_sum (s := univ) (fun j _ => b j)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have d : (∑ j, v Y j) ≤ (∑ j, v X j) + ((m:ℝ)+1)*16 := by linarith only [h]
  have p : 0 ≤ c/(a*((m:ℝ)+1)) := by positivity
  have u : c/(a*((m:ℝ)+1)) * (((m:ℝ)+1)*16) = 16*c/a := by field_simp
  simp only [weight]
  rw [← exp_add,exp_le_exp]
  unfold v at d
  linarith only [mul_le_mul_of_nonneg_left d p,u]

def exitCost (a c R : ℝ) := bridgePrice * exp (-(1/256)*R^2/(a*c))

omit ha hc in
theorem exitCost_pos (a c R : ℝ) : 0 < exitCost a c R :=
  mul_pos bridgePrice_pos (exp_pos _)

theorem exit_absorb {R : ℝ} (b : 64*c ≤ R) :
    exp (16*c/a) * bridgeCost (a*c) R ≤ exitCost a c R := by
  rw [bridgeCost,exitCost,mul_left_comm,← exp_add,mul_le_mul_iff_right₀ bridgePrice_pos,
    exp_le_exp]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 64*c) b 2
  field_simp
  nlinarith only [h]

omit hc in
theorem exit_monotone {s : ℝ} (hs : 0 < s) (w : s ≤ c) (R : ℝ) :
    exitCost a s R ≤ exitCost a c R := by
  unfold exitCost
  apply mul_le_mul_of_nonneg_left _ bridgePrice_pos.le
  rw [exp_le_exp,neg_mul,neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left w ha.le)

end KSVacuum.Physical.PW.Micro
