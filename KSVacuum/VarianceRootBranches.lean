import KSVacuum.VarianceRootMorse

/-!
# Individual source roots before and after recentering in the stationary chart
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Perturbed.Radial
variable {I : Type} [Fintype I] [DecidableEq I] {x : Space I} {k n : ℕ}
  {G : Hessian.Grid (I × Fin 3)} {f : Space I → ℝ} {U : Fields (I × Fin 3)}
  {α β B C V c M L R D S : ℝ}
  (t : Well G α c M V R L k f) (hr : 0 < R) (hc : R ≤ cubeSize V α c M L k)
  (p : 0 < β) (h : ∀ x ∈ closedBall 0 R, Spatial G β 11 B x f)
  (pairs : ∀ i j : I × Fin 3, i.1 = j.1 → G.d i j = 0)
variable {J : Type} [Fintype J] {W : J → Fields (I × Fin 3)}
  {ρ : J → I × Fin 3} {γ : ℝ} (g : 0 < γ) (b : 0 ≤ C)
  (l : ∀ j r, ∀ z ∈ closedBall 0 R, Test z 8 (attenuate G γ (ρ j)) C (W j r))
  (u : ∀ r, ∀ z ∈ closedBall 0 R, ∑ j, W j r z = U r z)

def branch (R : ℝ) (f : Space I → ℝ) (W : J → Fields (I × Fin 3)) :
    J ⊕ I → Fields (I × Fin 3) :=
  Sum.elim (fun j r => Coordinates.shifted R f (W j r))
    (fun i r => if r = 0 then diagBlock R f i else fun _ => 0)

def place (ρ : J → I × Fin 3) : J ⊕ I → I × Fin 3 :=
  Sum.elim ρ (fun i => (i,0))

def branchRate (V α c M β B R γ : ℝ) (k : ℕ) :=
  min (transformRate V α c M β B R k) (min γ (blockRate V α c M β B R k))

def branchCost (V α c M β B R C : ℝ) (k : ℕ) :=
  C + blockCost V α c M β B R k

attribute [local irreducible] transformRate blockRate blockCost

omit [DecidableEq I] in
theorem translate_test {F : Space I → ℝ} {z : Space I} {i : I × Fin 3}
    (e : Test (z+x) 8 (attenuate G γ i) C F) :
    Test x 8 (attenuate G γ i) C (fun y => F (z+y)) := by
  refine ⟨e.smooth.comp (f := fun y => z+y) x (by fun_prop),e.pos,?_,?_⟩
  · intro r hr j
    rw [entry,iteratedFDeriv_comp_add_left]
    exact e.bound r hr j
  intro r hr j a
  rw [entry,iteratedFDeriv_comp_add_left]
  exact e.leg r hr j a

include t hr hc p h

include u in
theorem branch_sum (r : ℕ) (hx : x ∈ ball 0 (R/2)) :
    ∑ j, branch R f W j r x = source R f U r x := by
  have a := u r _ (in_cube t.half (ball_subset_closedBall hx))
  have d := diag_sum t hr hc p h hx
  rw [Fintype.sum_sum_type]
  by_cases e : r = 0
  · simp only [branch,Sum.elim_inl,Sum.elim_inr,ite_eq_left e,Coordinates.shifted,source,a,d]
  simp only [branch,Sum.elim_inl,Sum.elim_inr,ite_eq_right e,Coordinates.shifted,source,a,sum_const_zero,add_zero]

include g b in
theorem branch_range :
    0 < branchRate V α c M β B R γ k ∧ 0 ≤ branchCost V α c M β B R C k := by
  have a := block_range t hr p h
  exact ⟨lt_min (t.chart_bounds hr hc p h).rate (lt_min g a.1),add_nonneg b a.2⟩

include pairs b l in
omit [Fintype J] in
theorem branch_test (hx : x ∈ ball 0 (R/2)) (j : J ⊕ I) (r : ℕ) :
    Test x 8 (attenuate G (branchRate V α c M β B R γ k) (place ρ j))
      (branchCost V α c M β B R C k) (branch R f W j r) := by
  have a := (block_range t hr p h).2
  cases j with
  | inl j =>
    have e := translate_test (l j r _ (in_cube t.half (ball_subset_closedBall hx)))
    exact e.weaken ((min_le_right ..).trans (min_le_left ..)) le_rfl
      (le_add_of_nonneg_right a)
  | inr i =>
    simp only [branch,Sum.elim_inr,place]
    split
    · exact (diag_test t hr hc p h pairs hx i).weaken
        ((min_le_right ..).trans (min_le_right ..)) le_rfl (le_add_of_nonneg_left b)
    exact Test.constant (by rw [abs_zero]; exact add_nonneg b a) (fun _ => (exp_pos _).le)

end KSVacuum.Perturbed.Variance.Roots
