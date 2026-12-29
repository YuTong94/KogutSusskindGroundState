import KSVacuum.VarianceRootDiagonalCost
import KSVacuum.VarianceRootInverseCost
import KSVacuum.VarianceRootPull
import KSVacuum.VarianceCostFinite

/-!
# Joint bounds for every input of the rooted variance recursion
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}
open Perturbed.Radial
variable {I J : Type} [Fintype I] [DecidableEq I] {x : Space I}
  {G : Hessian.Grid (I × Fin 3)} {k : ℕ} {V α c U R : ℝ}
  {T : E → Space I → ℝ} {W : E → J → Fields (I × Fin 3)}
  (a : MixedChart G A α c U V R D k K L T)
  (e : z ∈ ball 0 A) (b : x ∈ ball 0 (R/2))
  (h : ∀ j r, ∀ u ∈ closedBall 0 R, Costed M (z,u) (fun y => W y.1 j r y.2))
namespace MixedChart

def branchPrice (A R : ℝ) (K L M : ℕ → ℝ) (V α c U : ℝ) (k n : ℕ) :=
  max (max (mixedComp M (shiftCost A R L) n) (3 * entryCost A R K L V α c U k n)) 0

def pulledPrice (A R : ℝ) (K L M : ℕ → ℝ) (V α c U : ℝ) (k : ℕ) :=
  mixedComp (branchPrice A R K L M V α c U k)
    (fun n => max (max A 1) (inverseCost A R K L V α c U k n))

attribute [local irreducible] shiftCost mixedComp entryCost inverseCost

include a e h

include b in
theorem branch_cost (j : J ⊕ I) (r : ℕ) :
    Costed (branchPrice A R K L M V α c U k) (z,x)
      (fun y => Roots.branch R (T y.1) (W y.1) j r y.2) := by
  cases j with
  | inl j =>
    have t : 1 ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    have q := (a.shift e b t).comp (h j r _ (a.along e b t))
    apply (q.mono (L := branchPrice A R K L M V α c U k)
      (fun _ => (le_max_left ..).trans (le_max_left ..))).replace
    exact Eventually.of_forall (fun _ => by simp only [Roots.branch,Sum.elim_inl,
      Coordinates.shifted,Function.comp_apply,shiftPath,one_smul])
  | inr i =>
    by_cases d : r = 0
    · simp only [Roots.branch,Sum.elim_inr,ite_eq_left d]
      have q := Costed.finsetBound (f := fun (c : Fin 3) (y : E × Space I) => chartEntry (averaged R (T y.1)) (i,c) y.2)
        univ (fun c _ => a.diagonal e b (i,c))
      simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at q
      exact q.mono fun _ => (le_max_right ..).trans (le_max_left ..)
    simp only [Roots.branch,Sum.elim_inr,ite_eq_right d]
    exact (Costed.constant _ (by simp : ‖(0:ℝ)‖ ≤ 0)).mono fun _ => le_max_right ..

theorem pulled [CompleteSpace E] (hx : x ∈ ball 0 (clipRadius V α c U R k/2))
    (j : J ⊕ I) (r : ℕ) :
    Costed (pulledPrice A R K L M V α c U k) (z,x)
      (fun y => pull V α c U R k (T y.1) (W y.1) j r y.2) := by
  have u := ((Costed.ident (mem_ball_zero_iff.mp e).le).first x).prod (a.inverse e hx)
  apply (u.comp (a.branch_cost e (a.solves e hx).1 h j r)).replace
  have t := truncate_near ((a.well z e).clip_pos a.radius) x (mem_ball_zero_iff.mp hx)
  filter_upwards [(continuous_snd.tendsto (z,x)).eventually t] with y hy
  simp only [pull,Function.comp_apply,hy]
  rfl

end MixedChart

end KSVacuum.Perturbed.Variance.Roots
