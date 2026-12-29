import KSVacuum.VarianceRootResidual

/-!
# Uniform logarithmic and coefficient estimates in terms of the number of retained roots
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {I : Type} [Fintype I] {x : I → ℝ} {f g : (I → ℝ) → ℝ}
  {p : (I → ℝ) → I → ℝ} {i : I} {U A : Fields I} {r s n : ℕ}
open Hessian Hessian.Coordinates
variable {G : Hessian.Grid I} {B C V α β : ℝ} {d t : ℕ}
  (geo : G.Growth V d) (v : 0 ≤ V) (e : 0 < α)
variable {J : Type} [Fintype J] {W : J → Fields I} {ρ : J → I} {D : ℝ}
variable {z : ℝ}

def decayRate (α : ℝ) := α/4/4/4/4

def perRoot (V α B D : ℝ) (d n : ℕ) :=
  rootedCost V (α/4) (siteCost V α B D d) d n

def pricePerRoot (V α B D : ℝ) (d : ℕ) :=
  factorCost V (decayRate α) (perRoot V α B D d 2) d 0

theorem Tracked.part_test (h : Tracked G α n 3 B x U A i) (a : r ≤ 3) :
    Test x n (attenuate G α i) (4*B) (part U A r) := by
  have l : ((range (r+1)).card : ℝ) ≤ 4 := by
    rw [card_range]
    exact_mod_cast show r+1 ≤ 4 by omega
  apply Test.weaken _ le_rfl le_rfl (mul_le_mul_of_nonneg_right l h.all.pos)
  refine finite_root (F := fun s => portion U A s (r-s)) fun s hs => ?_
  rw [mem_range] at hs
  exact h.one s (by omega) _ (by omega)

namespace Split
variable (h : Split p U W) (o : Occupancy ρ D) (m : 0 ≤ D) (b : 0 ≤ B)
include geo v e h o m b

theorem estimated_part
    (u : ∀ j, ∀ r ≤ 3, Test x (n+6) (attenuate G α (ρ j)) B (W j r))
    (j : J) (a : r ≤ 3) :
    Test x n (attenuate G (decayRate α) (ρ j)) (4 * perRoot V α B D d n)
      (part U (W j) r) :=
  (h.tracked geo v e o m b u j).part_test a

variable (u : ∀ x j, ∀ r ≤ 3, Test x 8 (attenuate G α (ρ j)) B (W j r))
include u

theorem extensive :
    Price U (Fintype.card J * pricePerRoot V α B D d) :=
  h.price_of_tracking geo v (by positivity : 0 < α/4/4/4/4)
    (ρ := ρ) (fun y j => h.tracked geo v e o m b (n := 2) (u y) j)

theorem logarithm (k : CompactRange p) (hz : 0 < z) (l : z ≤ 1) :
    0 < normalized z (cubic z U) ∧
      |-log (normalized z (cubic z U)) - ∑ j, contribution U (W j) z| ≤
        82*(Fintype.card J * pricePerRoot V α B D d)*z^4 :=
  h.heat k (h.extensive geo v e o m b u) hz l

theorem integral_estimate (k : CompactRange p) (hz : 0 < z) (l : z ≤ 1)
    {E A : (I → ℝ) → ℝ} {S : Set (I → ℝ)} {a : ℝ}
    (q : Hessian.expansion E A (cubic z U) S a z) :
    let Z := ∫ x in S, exp (-E x/z - A x)
    0 < Z ∧ |-log Z - (E 0/z - log ((√(2*π*z))^Fintype.card I) +
      ∑ j, contribution U (W j) z)| ≤
        82*(Fintype.card J * pricePerRoot V α B D d)*z^4 +
          4*Fintype.card I*Scales.tail (a^2/4) z :=
  h.restricted k (h.extensive geo v e o m b u) hz l q

end Split

end KSVacuum.Perturbed.Variance.Roots
