import KSVacuum.VarianceRootPairInverse
import KSVacuum.VarianceRootPairBranch
import KSVacuum.VarianceRootPull

/-!
# Exterior comparison for every pulled input before variance contraction
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Perturbed.Radial
variable {I J : Type} [Fintype I] [DecidableEq I] {G : Hessian.Grid (I × Fin 3)}
  {a i : I × Fin 3} {α β γ η ξ c A B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : Space I} {f g : Space I → ℝ}
  (p : 0 < ξ) (z₀ : PotentialPair G γ c M V d R L β B a S α A C f g)
  (pairs : ∀ i j : I × Fin 3, i.1 = j.1 → G.d i j = 0)
variable {F H : Space I → ℝ} {Y : ℝ} {ρ : J → I × Fin 3}
  {U W : J → Fields (I × Fin 3)}
  (l : α ≤ ξ/2) (e : 0 ≤ D)
  (t : ∀ j r, ∀ z ∈ closedBall 0 R, Test z 8 (attenuate G ξ (ρ j)) Y (U j r))
  (h : ∀ j r, ∀ z ∈ closedBall 0 R, |U j r z - W j r z| ≤ D * depthWeight G α a S (ρ j))


def pullChangeRate (V γ c M β B R α ξ : ℝ) (d : ℕ) :=
  min (inverseChangeRate V γ c M β B R α d)
    (min (branchRate V γ c M β B R ξ d / 2) (branchMotionRate V γ c M β B R α d))

def pullChangeCost (V γ c M β B R A C ξ Y D : ℝ) (d : ℕ) :=
  branchCost V γ c M β B R Y d * price V (branchRate V γ c M β B R ξ d) d *
    inverseChange V γ c M β B R A C d + branchMotionCost V γ c M β B R A C ξ Y D d

attribute [local irreducible] inverseChangeRate branchRate branchMotionRate branchCost
  inverseChange branchMotionCost

namespace PotentialPair
variable (y₀ : 0 ≤ Y)
include z₀ p

theorem pull_positive : 0 < pullChangeRate V γ c M β B R α ξ d := by
  have q := branch_range z₀.first z₀.radius z₀.small z₀.rate z₀.control p (le_rfl : (0:ℝ) ≤ 0)
  exact lt_min z₀.inverse_rate (lt_min (half_pos q.1) z₀.branch_rate)

include pairs l t h y₀ in
theorem pull_change (hx : x ∈ closedBall 0 (comparisonRadius V γ c M R L d))
    (j : J ⊕ I) (r : ℕ) :
    |pull V γ c M R d f U j r x - pull V γ c M R d g W j r x| ≤
      pullChangeCost V γ c M β B R A C ξ Y D d *
      depthWeight G (pullChangeRate V γ c M β B R α ξ d) a S (place ρ j) := by
  let η₀ := pullChangeRate V γ c M β B R α ξ d
  have u : η₀ ≤ inverseChangeRate V γ c M β B R α d := min_le_left ..
  have y : η₀ ≤ branchRate V γ c M β B R ξ d / 2 :=
    (min_le_right ..).trans (min_le_left ..)
  have w : η₀ ≤ branchMotionRate V γ c M β B R α d :=
    (min_le_right ..).trans (min_le_right ..)
  have q := branch_range z₀.first z₀.radius z₀.small z₀.rate z₀.control p y₀
  have g₀ := z₀.inside hx
  have v := z₀.first.family
  have b := depth_variation (z₀.pull_positive p) q.1 v.geometry v.volume
    (convex_ball 0 (R/2))
    (fun _ hz => branch_test z₀.first z₀.radius z₀.small z₀.rate z₀.control pairs y₀ t hz j r)
    (by norm_num) y z₀.inverse_cost g₀.1 g₀.2.1 (a := a) (S := S)
    (fun i => (z₀.inverse_change hx i).trans
      (mul_le_mul_of_nonneg_left (depth_mono u a S i) z₀.inverse_cost))
  have e := z₀.branch_change p pairs l t h g₀.2.2 j r
  have c : 0 ≤ branchMotionCost V γ c M β B R A C ξ Y D d := by
    unfold branchMotionCost
    exact (abs_nonneg _).trans (le_max_right ..)
  simp only [pull,Function.comp_apply,z₀.clip hx]
  rw [pullChangeCost,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add b
    (e.trans (mul_le_mul_of_nonneg_left (depth_mono w a S _) c)))

end PotentialPair

end KSVacuum.Perturbed.Variance.Roots
