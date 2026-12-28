import KSVacuum.GridCoordinates
import KSVacuum.LinkDegrees

/-!
# Per-link degree of the tensor approximation

Construct the tensor Bernstein polynomial as a continuous function
in the word span. No table of coefficients is needed by the circuit.
-/

noncomputable section
open Finset
open scoped unitInterval
namespace KSVacuum.Quadrature
open Physical Physical.Test Haar

variable {N k : ℕ} {b L : ℝ}

def affineCoord (t : Position N) : Functions N :=
  (1/2:ℂ) • (1 + coord t.1 (frame4 t.2))

theorem affineCoord_at (t : Position N) (U : Config N) : affineCoord t U = ((cube U t:ℝ):ℂ) := by
  simp only [affineCoord,smul_apply,add_apply,one_apply,coord_eval,cube,position,smul_eq_mul]
  push_cast
  ring

theorem affineCoord_mem (t : Position N) : affineCoord t ∈ degrees (count t) :=
  (degrees _).smul_mem _ ((degrees _).add_mem (degrees_one _) (coordinate_degree t))

def basis (t : Position N) (a : Fin (k+1)) :=
  (k.choose a:ℂ) • (affineCoord t ^ a.val * (1-affineCoord t) ^ (k-a.val))

theorem basis_at (t : Position N) (a : Fin (k+1)) (U : Config N) :
    basis t a U = (bernstein k a (cube U t):ℂ) := by
  rw [basis,smul_apply,mul_apply,pow_apply,pow_apply,sub_apply,one_apply,affineCoord_at,
    smul_eq_mul,bernstein_apply]
  push_cast
  ring

theorem basis_mem (t : Position N) (a : Fin (k+1)) : basis t a ∈ degrees (k • count t) := by
  have e := affineCoord_mem t
  have h := degrees_mul (degrees_pow e a.val)
    (degrees_pow ((degrees _).sub_mem (degrees_one _) e) (k-a.val))
  rw [← add_smul, Nat.add_sub_of_le a.is_le] at h
  exact (degrees _).smul_mem _ h

theorem weights_mem (a : Box N k) : ∏ t, basis t (a t) ∈ cut N (4*k) :=
  tensor_degree (fun t => basis_mem t (a t))

theorem weights_at (a : Box N k) (U : Config N) :
    (∏ t, basis t (a t)) U = (weightsAt k (cube U) a:ℂ) := by
  rw [prod_apply,weightsAt,Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => basis_at _ _ _

theorem polynomial_approximation (hk : 0 < k) (hb : 0 < b) (he : b^2 = k)
    {f : Config N → ℂ} (hL : 0 ≤ L)
    (hl : ∀ U V, ‖f U - f V‖ ≤ L * deviation (cube U) (cube V)) :
    ∃ g : Functions N, g ∈ cut N (4*k) ∧ ∀ U,
      ‖f U - g U‖ ≤ 2*L*(8*(N:ℝ)^2/b) := by
  obtain ⟨a,ha⟩ := sample_approximation (c := cube) cube_continuous hk hb he hL hl
  refine ⟨∑ r : Box N k, a r • (∏ t, basis t (r t)),
    Submodule.sum_mem _ fun i _ => (cut _ _).smul_mem _ (weights_mem i),fun U => ?_⟩
  specialize ha U
  rw [position_card] at ha
  push_cast at ha
  simp only [sum_apply,smul_apply,smul_eq_mul,weights_at]
  exact ha

end KSVacuum.Quadrature
