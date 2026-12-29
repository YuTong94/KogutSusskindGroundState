import KSVacuum.VarianceRootBranches
import KSVacuum.MorseInputs

/-!
# Pullback of every separate root through the inverse Morse chart and the cutoff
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

def pull (V α c M R : ℝ) (k : ℕ) (f : Space I → ℝ) (W : J → Fields (I × Fin 3)) :
    J ⊕ I → Fields (I × Fin 3) :=
  fun j r => (branch R f W j r ∘ inverseField R f) ∘ truncate (clipRadius V α c M R k)

def pullRate (V α c M β B R γ : ℝ) (k : ℕ) :=
  composeRate (composeRate (branchRate V α c M β B R γ k) 8) 8

def pullCost (V α c M β B R γ C : ℝ) (k : ℕ) :=
  let a := branchRate V α c M β B R γ k
  composeCost V (composeRate a 8) (clipCost (clipRadius V α c M R k) 8) k 8 *
    (composeCost V a (transformPrice V α c M β B R k) k 8 * branchCost V α c M β B R C k)

attribute [local irreducible] composeRate composeCost transformRate transformPrice branchCost clipCost
  branchRate

include t hr hc p h

include u in
theorem pull_sum (r : ℕ) :
    inputs V α c M R k f U r = fun y => ∑ j, pull V α c M R k f W j r y := by
  rw [t.input_formula hr hc (fun _ hz => (h _ hz).smooth)]
  funext y
  have a := (t.averaged_family.inner_inverse (contractions hr.le hc).2 (half_pos hr) _
    (truncate_mem (t.clip_pos hr) y)).1
  exact (branch_sum t hr hc p h u r a).symm

include g b

theorem pull_range :
    0 < pullRate V α c M β B R γ k ∧ 0 ≤ pullCost V α c M β B R γ C k := by
  have a := branch_range t hr hc p h g b
  have d := (compose_rate a.1 8).1
  have e := (t.chart_bounds hr hc p h).inverseSize
  have v := t.family.volume
  exact ⟨(compose_rate d 8).1,mul_nonneg
    (zero_le_one.trans (compose_cost (s := k) d v (clipCost_pos (t.clip_pos hr) 8) 8))
    (mul_nonneg (zero_le_one.trans (compose_cost (s := k) a.1 v e 8)) a.2)⟩

include pairs l

omit [Fintype J] in
theorem pull_test (x : Space I) (j : J ⊕ I) (r : ℕ) :
    Test x 8 (attenuate G (pullRate V α c M β B R γ k) (place ρ j))
      (pullCost V α c M β B R γ C k) (pull V α c M R k f W j r) := by
  have a := (branch_range t hr hc p h g b).1
  have v := t.clip_pos hr
  have hy := truncate_mem v x
  have hx := (t.averaged_family.inner_inverse (contractions hr.le hc).2 (half_pos hr) _ hy).1
  have d := t.chart_bounds hr hc p h
  have e : branchRate V α c M β B R γ k ≤ transformRate V α c M β B R k := by
    rw [branchRate]; exact min_le_left ..
  have i := (branch_test t hr hc p h pairs b l hx j r).compose a
    t.family.geometry t.family.volume d.inverseSize ((d.inverse _ hy).weaken e le_rfl)
  exact i.compose (compose_rate a 8).1 t.family.geometry t.family.volume
    (clipCost_pos v 8) (Radial.localized v x pairs _ _)

include u in
theorem pull_split :
    Split (pin (clipRadius V α c M R k)) (inputs V α c M R k f U) (pull V α c M R k f W) := by
  refine ⟨fun j r => ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_),fun x => ?_⟩,
    pull_sum t hr hc p h u⟩
  · exact (pull_test t hr hc p h pairs g b l x j r).smooth
  exact translate_germs (t.clip_pos hr) x (branch R f W j r ∘ inverseField R f)

end KSVacuum.Perturbed.Variance.Roots
