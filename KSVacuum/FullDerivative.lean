import KSVacuum.SimulationSpeed

/-!
# The full first and second derivatives in the revised transport proof
-/

noncomputable section
open Filter Module
namespace KSVacuum.Physical.Ramp
open Poly Adiabatic
attribute [local instance] complete
set_option maxRecDepth 8000

variable {N m n S : ℕ} {hn : 0 < N} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (U : E →ₗᵢ[ℂ] States hn j) (hm : 1 < m)
  {X g a ν t x u : ℝ}

def acceleration (a X t : ℝ) :=
  (2*(X-a)^2/affine a X t^3) • raw U hm 1

theorem acceleration_half (a X t : ℝ) :
    acceleration U hm a X t = (1/2:ℝ) • firstV' U hm a X t := by
  rw [acceleration,firstV',smul_smul]
  congr 1
  ring

theorem velocity_deriv (h : 0 < affine a X t) :
    HasDerivAt (velocity U hm a X) (acceleration U hm a X t) t := by
  have v (z : ℝ) : velocity U hm a X z =
      ((X-a)/2) • electricOp U + (1/2:ℝ) • firstV U hm a X z := by
    rw [velocity,firstV,smul_smul,sub_eq_add_neg,← neg_smul]
    congr 2
    ring
  rw [funext v,acceleration_half]
  exact ((firstV_deriv U hm h).const_smul (1/2:ℝ)).const_add _

def accelerationCoeff (X : ℝ) := 48*X^2*(D X)^3

theorem acceleration_bound (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S) (ht : t ∈ interval) :
    ‖acceleration U hm (initial X S) X t‖ ≤ accelerationCoeff X * (S:ℝ)^388 := by
  rw [acceleration_half,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact (mul_le_mul_of_nonneg_left (scheduled_bounds U hm hX hS hN ht).2.2
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by unfold accelerationCoeff; ring)

theorem full_data (hE : ‖electricOp U‖ ≤ 4*(S:ℝ)^474) (hX : 0 < X)
    (hS : 2 ≤ S) (hN : N ≤ S) :
    RampData (up U hm (initial X S) X) (velocity U hm (initial X S) X)
      0 (speedCoeff X * (S:ℝ)^474) (accelerationCoeff X * (S:ℝ)^388) := by
  obtain ⟨ha,k⟩ := initial_range hX hS
  have r (t) (ht : t ∈ interval) : 0 < affine (initial X S) X t :=
    ha.trans_le (affine_range (k.trans (half_le_self hX.le)) ht).1
  constructor
  · intro t ht
    refine ⟨0,by simp,?_⟩
    rw [zero_smul,zero_add]
    exact (first_deriv U hm (r t ht)).hasDerivWithinAt
  intro t ht
  refine ⟨?_,_,(velocity_deriv U hm (r t ht)).hasDerivWithinAt,acceleration_bound U hm hX hS hN ht⟩
  obtain ⟨d,p,b⟩ := up_speed hm U hE hX hS hN ht
  have q : HasDerivWithinAt (up U hm (initial X S) X) (velocity U hm (initial X S) X t)
      interval t := (first_deriv U hm (r t ht)).hasDerivWithinAt
  have l := uniqueDiffOn_Icc zero_lt_one t ht
  rw [← q.derivWithin l,p.derivWithin l]
  exact b

end KSVacuum.Physical.Ramp
