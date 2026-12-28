import KSVacuum.HaarKernel
import KSVacuum.GaugeLift
import KSVacuum.SectorReduction

/-!
# Finite-dimensional eigenspaces of the form and their gauge symmetry
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar
set_option maxHeartbeats 180000

variable {N m : ℕ} (p : Problem N m) {x u r t : ℝ}


namespace Problem

def eigenspace (r : ℝ) : Submodule ℂ p.State where
  carrier := {v | ∀ w, pair p.hm p.x p.u w v = (r:ℂ) * ⟪w,v⟫_ℂ}
  zero_mem' w := by simp [pair,electric_zero]
  add_mem' {v z} hv hz w := by rw [pair_add,hv,hz,inner_add_right,mul_add]
  smul_mem' c z hz w := by
    rw [pair_smul,hz,inner_smul_right (𝕜 := ℂ) w z,mul_left_comm]

theorem eigenspace_energy {v : p.State} (h : v ∈ p.eigenspace r) :
    p.Q v = r * ‖v‖^2 := by
  have e := h v
  rw [pair_diag,inner_self_eq_norm_sq_to_K] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  exact e

instance finite_eigenspace (r : ℝ) : FiniteDimensional ℂ (p.eigenspace r) := by
  obtain ⟨n,hn⟩ := (p.diverges.eventually (eventually_gt_atTop r)).exists
  let T : p.eigenspace r →ₗ[ℂ] (Fin n → ℂ) :=
    LinearMap.pi (fun i => (innerSL ℂ (p.vector i.val)).toLinearMap.comp (p.eigenspace r).subtype)
  refine FiniteDimensional.of_injective (V₂ := Fin n → ℂ) T ?_
  intro a b hab
  apply sub_eq_zero.mp
  let v := a-b
  have b : p.Beyond n v.val := by
    intro i hi
    change ⟪p.vector i,a.val-b.val⟫_ℂ = 0
    rw [inner_sub_right,sub_eq_zero]
    exact congrFun hab ⟨i,hi⟩
  have k := (p.lower b).trans_eq (p.eigenspace_energy v.property)
  by_contra ne
  change v ≠ 0 at ne
  have w : 0 < ‖v.val‖ := norm_pos_iff.mpr (fun e => ne (Subtype.ext e))
  exact hn.not_ge (le_of_mul_le_mul_right k (by positivity))

def eigenspaceL2 (r : ℝ) : Submodule ℂ (Hilbert N) :=
  (p.eigenspace r).map (domain p.pos p.j).subtype

instance finite_modes (r : ℝ) : FiniteDimensional ℂ (p.eigenspaceL2 r) := by
  unfold eigenspaceL2
  infer_instance

end Problem

variable (hn : 0 < N) (hm : 1 < m) (g : Gauge N)

theorem gauge_pair_re (x u : ℝ) (w v : States hn .full) :
    (pair hm x u (gaugeAct hn g w) (gaugeAct hn g v)).re = (pair hm x u w v).re := by
  have e := subtraction hm x u (gaugeAct hn g w) (gaugeAct hn g v)
  rw [← map_sub,gauge_form,gauge_form,gauge_form,subtraction] at e
  linarith only [e]

theorem gauge_pair (x u : ℝ) (w v : States hn .full) :
    pair hm x u (gaugeAct hn g w) (gaugeAct hn g v) = pair hm x u w v := by
  apply Complex.ext (gauge_pair_re hn hm g x u w v)
  have h := gauge_pair_re hn hm g x u w (Complex.I • v)
  rw [map_smul,pair_smul,pair_smul,Complex.mul_re,Complex.mul_re,Complex.I_re,
    Complex.I_im] at h
  linarith only [h]

end KSVacuum.Physical
