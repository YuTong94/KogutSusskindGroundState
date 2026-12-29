import KSVacuum.VarianceRootBounds

/-!
# Passage from retained-site estimates to bounds for the full action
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

def Occupancy (ρ : J → I) (D : ℝ) :=
  ∀ i, ((univ.filter (fun j => ρ j = i)).card : ℝ) ≤ D

theorem group_sites (ρ : J → I) (w : I → ℝ) :
    ∑ j, w (ρ j) = ∑ i, ((univ.filter (fun j => ρ j = i)).card : ℝ) * w i := by
  calc
    _ = ∑ j, ∑ i, if ρ j = i then w i else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]

include geo v e

theorem Occupancy.shell (o : Occupancy ρ D) (m : 0 ≤ D) (i : I) :
    ∑ j, exp (-(α/2)*G.d i (ρ j)) ≤ D*price V α d := by
  rw [group_sites ρ (fun k => exp (-(α/2)*G.d i k))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (geo.shell v e i) m)
  rw [mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (o k) (exp_pos _).le

theorem Occupancy.collect (o : Occupancy ρ D) (m : 0 ≤ D) (b : 0 ≤ B)
    {F : J → (I → ℝ) → ℝ}
    (a : ∀ j, Test x n (attenuate G α (ρ j)) B (F j)) :
    Spatial G (α/4) n (B*(D*price V α d)) x (fun y => ∑ j, F j y) := by
  have c := mul_nonneg m (price_nonneg v e d)
  refine ⟨ContDiffAt.sum (fun j _ => (a j).smooth),mul_nonneg b c,?_⟩
  intro r hr j k l
  rw [entry_total j (fun t => (a t).smooth.of_le (by simp)),mul_right_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (o.shell geo v e m (j k))
    (mul_nonneg b (exp_pos _).le))
  rw [mul_sum]
  exact sum_le_sum fun t _ => split_legs e b _ _ _ ((a t).leg r hr j k) ((a t).leg r hr j l)

def siteCost (V α B D : ℝ) (d : ℕ) := max B (B*(D*price V α d))

theorem Split.tracked (a : Split p U W) (o : Occupancy ρ D) (m : 0 ≤ D) (b : 0 ≤ B)
    (u : ∀ j, ∀ r ≤ 3, Test x (n+6) (attenuate G α (ρ j)) B (W j r)) (j : J) :
    Tracked G (α/4/4/4/4) n 3 (rootedCost V (α/4) (siteCost V α B D d) d n)
      x U (W j) (ρ j) := by
  have l : B ≤ siteCost V α B D d := le_max_left ..
  apply rooted_derivatives geo v (by positivity) (b.trans l)
  · intro r hr
    rw [a.together]
    exact (o.collect geo v e m b (F := fun t => W t r) (fun t => u t r hr)).weaken
      le_rfl le_rfl (le_max_right ..)
  exact fun r hr => (u j r hr).weaken (by linarith) le_rfl l

end KSVacuum.Perturbed.Variance.Roots
