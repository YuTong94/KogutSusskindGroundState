import KSVacuum.EllipticCoverEnergyResolvent

/-!
# Strict positivity of each massive resolvent, also on the infinite lattice
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}

theorem invert (e : Frame G) (k : ℕ) (ha : 0 < a) (u : Signal G p) :
    (Walk.denom k a:ℂ) • invMass e k a u -
      ((4*k^2:ℝ):ℂ) • hop e (invMass e k a u) = u := by
  have d : (Walk.denom k a:ℂ) ≠ 0 := by exact_mod_cast (Walk.denom_pos k ha).ne'
  have t := congrArg ((Walk.denom k a:ℂ) • ·) (recursion e k ha u)
  simp only [smul_add,smul_smul,mul_inv_cancel₀ d,one_smul] at t
  rw [t,Walk.ratio,Complex.ofReal_div,mul_div_cancel₀ _ d,add_sub_cancel_right]

theorem invMass_zero (e : Frame G) (k : ℕ) (ha : 0 < a) (u : Signal G p) :
    invMass e k a u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  simpa only [h,smul_zero,map_zero,sub_zero] using (invert e k ha u).symm

theorem invMass_left (e : Frame G) (k : ℕ) (ha : 0 < a) (u v : Signal G 2) :
    ⟪invMass e k a u,v⟫_ℂ = ⟪u,invMass e k a v⟫_ℂ := by
  calc
    _ = ⟪invMass e k a u,(Walk.denom k a:ℂ) • invMass e k a v -
        ((4*k^2:ℝ):ℂ) • hop e (invMass e k a v)⟫_ℂ := by rw [invert e k ha v]
    _ = ⟪(Walk.denom k a:ℂ) • invMass e k a u -
        ((4*k^2:ℝ):ℂ) • hop e (invMass e k a u),invMass e k a v⟫_ℂ := by
      simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
        Complex.conj_ofReal,hop_left]
    _ = _ := by rw [invert e k ha u]

theorem positive (e : Frame G) (k : ℕ) (ha : 0 < a) (u : Signal G 2) :
    a^2 * ‖invMass e k a u‖^2 ≤ (⟪u,invMass e k a u⟫_ℂ).re := by
  let v := invMass e k a u
  have t : ⟪u,v⟫_ℂ = (Walk.denom k a:ℂ) * ⟪v,v⟫_ℂ -
      ((4*k^2:ℝ):ℂ) * ⟪hop e v,v⟫_ℂ := by
    have h : (Walk.denom k a:ℂ) • v - ((4*k^2:ℝ):ℂ) • hop e v = u := invert e k ha u
    rw [← h,inner_sub_left,inner_smul_left,inner_smul_left,Complex.conj_ofReal,Complex.conj_ofReal]
  have q : (⟪hop e v,v⟫_ℂ).re ≤ ‖v‖^2 :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right (hop_norm e v) (norm_nonneg _)))
  change a^2 * ‖v‖^2 ≤ (⟪u,v⟫_ℂ).re
  rw [t,Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,show ⟪v,v⟫_ℂ = (‖v‖:ℂ)^2 from inner_self_eq_norm_sq_to_K v,
    ← Complex.ofReal_pow,Complex.ofReal_re,Walk.denom]
  nlinarith [mul_le_mul_of_nonneg_left q (sq_nonneg (k:ℝ))]

theorem invMass_comm (e : Frame G) (k : ℕ) (ha : 0 < a) (z : G) (u : Signal G p) :
    invMass e k a (move z u) = move z (invMass e k a u) := by
  refine (invMass_sum e k ha (move z u)).unique ?_
  refine ((move z).hasSum (invMass_sum e k ha u)).congr_fun fun n => ?_
  rw [map_smul,power_comm]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
