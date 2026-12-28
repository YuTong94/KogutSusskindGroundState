import KSVacuum.StepPowers
import KSVacuum.SimulationSpeed

/-!
# Scheduled splitting schemes on the actual Hamiltonians

The node interface asks for a single isometry and a family of
diagonals whose compressions are uniformly accurate.
-/

noncomputable section
open Module
namespace KSVacuum.Simulation
open Physical Physical.Poly Physical.Ramp Adiabatic
attribute [local instance] Physical.Ramp.complete
set_option maxRecDepth 8000

variable {N m S : ℕ} {hn : 0 < N} {hm : 1 < m} {X x u : ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {J : band hn .full (twiceSpin S) →ₗᵢ[ℂ] F} {Z : ℝ → ℝ → F →L[ℂ] F}

def stepConstant (X : ℝ) := 2+2*(2*X+24*D X)^2+speedCoeff X

theorem simulation_power (hX : 0 < X) (hS : 2 ≤ S) :
    error ((S:ℝ)^530) (kineticLimit X S+potentialLimit X S) (speedLimit X S)
      (nodeTolerance S) (gateTolerance S) (steps S) ≤ stepConstant X/(S:ℝ)^10 := by
  have p : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have h : 0 < D X := by unfold D; positivity
  apply step_powers hS (by unfold speedCoeff; positivity)
    (by unfold kineticLimit potentialLimit; positivity) _ le_rfl
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ p (by decide)) (by positivity))

structure Nodes (hn : 0 < N) (hm : 1 < m) (X : ℝ) (S : ℕ)
    (J : band hn .full (twiceSpin S) →ₗᵢ[ℂ] F) (Z : ℝ → ℝ → F →L[ℂ] F) : Prop where
  symm : ∀ x u, (Z x u).toLinearMap.IsSymmetric
  size : ∀ x, initial X S ≤ x → ∀ u, 0 ≤ u → u ≤ 1 → ‖Z x u‖ ≤ potentialLimit X S
  close : ∀ x, initial X S ≤ x → x ≤ X → ∀ u, 0 ≤ u → u ≤ 1 →
    ‖sandwich J (Z x u) - V hn .full (twiceSpin S) hm x u‖ ≤ nodeTolerance S

namespace Nodes
variable (d : Nodes hn hm X S J Z) (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S)
include d hX hS hN

theorem local_approx (hx : initial X S ≤ x) (hl : x ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Approximation (K hn .full (twiceSpin S) x) (V hn .full (twiceSpin S) hm x u)
      J (Z x u) (kineticLimit X S) (potentialLimit X S) (nodeTolerance S) :=
  ⟨K_symm _ _ _ _,d.symm x u,
    K_bound _ _ hS hN ((initial_range hX hS).1.le.trans hx) hl,
    V_bound _ _ _ _ hX hS hN hx hu hu',d.size x hx u hu hu',d.close x hx hl u hu hu'⟩

theorem first :
    Scheme (up (embed hn .full (twiceSpin S)) hm (initial X S) X)
      (fun t => K hn .full (twiceSpin S) (affine (initial X S) X t))
      (fun t => V hn .full (twiceSpin S) hm (affine (initial X S) X t) 1)
      J (fun t => Z (affine (initial X S) X t) 1)
      (kineticLimit X S) (potentialLimit X S) (nodeTolerance S) := by
  refine ⟨fun _ _ => rfl,fun t ht => ?_⟩
  have h := affine_range ((initial_range hX hS).2.trans (half_le_self hX.le)) ht
  exact d.local_approx hX hS hN h.1 h.2 zero_le_one le_rfl

theorem second :
    Scheme (down (embed hn .full (twiceSpin S)) hm X)
      (fun _ => K hn .full (twiceSpin S) X)
      (fun t => V hn .full (twiceSpin S) hm X (1-t)) J (fun t => Z X (1-t))
      (kineticLimit X S) (potentialLimit X S) (nodeTolerance S) :=
  ⟨fun _ _ => rfl,fun _ ht => d.local_approx hX hS hN
    ((initial_range hX hS).2.trans (half_le_self hX.le)) le_rfl
    (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1)⟩

end Nodes
end KSVacuum.Simulation
