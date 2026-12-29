import KSVacuum.EllipticCoverEnergyFlowCutoff

/-!
# Polynomially growing scalar potentials obey the summable cutoff condition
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

namespace Flow

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}
variable (z : CompleteGrid g f c B α) (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α)
    (D : Responses g f c) (v : Energy.Lattice)
variable (J : Finset Index) (F : Coeff)
variable (W : Energy.Lattice → ℂ) (I : Finset Energy.Lattice)

def steps (v : Energy.Lattice) := max v.2.1.natAbs v.2.2.natAbs + v.1.natAbs

def PolynomialGrowth (W : Energy.Lattice → ℂ) :=
  ∃ (d : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ v, ‖W v‖ ≤ A * (1 + (steps v : ℝ))^d

theorem steps_tip (j : Index) : steps (tip j) ≤ steps (origin j) + 1 := by
  rcases j with ⟨τ,a,x,y⟩
  fin_cases a <;> simp [steps,tip,origin] <;> omega

theorem steps_origin (j : Index) :
    (steps (origin j) : ℝ) ≤ steps v + rootDist v j := by
  have l (a b : ℤ) : b.natAbs ≤ a.natAbs + (a-b).natAbs :=
    (show b.natAbs = (a-(a-b)).natAbs by rw [sub_sub_cancel]).trans_le (Int.natAbs_sub_le _ _)
  simp only [steps,origin,rootDist,radius]
  norm_cast
  rw [add_add_add_comm]
  exact Nat.add_le_add (max_le
    ((l _ _).trans (Nat.add_le_add (le_max_left ..) (le_max_left ..)))
    ((l _ _).trans (Nat.add_le_add (le_max_right ..) (le_max_right ..)))) (l _ _)

theorem polynomial_exp {γ : ℝ} (p : 0 < γ) (d : ℕ) {x : ℝ} (h : 0 ≤ x) :
    x^d ≤ ((d.factorial:ℝ) / γ^d) * exp (γ*x) := by
  have a := Real.pow_div_factorial_le_exp (γ*x) (by positivity) d
  rw [mul_pow,div_le_iff₀ (by positivity : 0 < (d.factorial:ℝ))] at a
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < γ^d),mul_comm]
  exact a.trans_eq (mul_comm ..)

theorem PolynomialGrowth.controlled {γ : ℝ} (p : 0 < γ) (h : PolynomialGrowth W) :
    Controlled v γ W := by
  obtain ⟨d,A,a,b⟩ := h
  let C := A * (d.factorial/γ^d) * exp (γ*(2+steps v))
  have l (j : Index) (s : Energy.Lattice) (u : steps s ≤ steps (origin j)+1) :
      ‖W s‖ ≤ C * exp (γ*rootDist v j) := by
    have t : 1+(steps s:ℝ) ≤ 2+steps v + rootDist v j := by
      have r : (steps s:ℝ) ≤ steps (origin j)+1 := by exact_mod_cast u
      linarith [steps_origin v j]
    refine (b s).trans ?_
    unfold C
    rw [mul_assoc _ (exp _),← exp_add,← mul_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) t _).trans
      (polynomial_exp p d (by linarith [(Nat.cast_nonneg (steps s) : 0 ≤ (steps s:ℝ))]))) a
  exact ⟨C+C,by unfold C; positivity,fun j => by
    rw [add_mul]
    exact add_le_add (l j _ (steps_tip j)) (l j _ (by omega))⟩

include hc z e w in
theorem Responses.gradient_zero (h : PolynomialGrowth W) (i : Index) :
    HasSum (fun j => gradient W j * D.matrix v i j) 0 := by
  have p := half_pos (quarter_rate w).pos
  exact Localized.limit v W (D.localized z hc e w v) p
    (PolynomialGrowth.controlled v W p h) i (fun I => D.gradient_finite z hc v W I i)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
