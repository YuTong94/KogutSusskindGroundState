import KSVacuum.VarianceRootExteriorFinal

/-!
# Uniform rooted comparisons from spatially summable physical input jets
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} {G : Hessian.Grid I} {i j k a : I}
  {α β γ η B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : I → ℝ} {f g : (I → ℝ) → ℝ}
  {H K P Q : Mat I}
  (p : 0 < α) (q : 0 < β) (l : α ≤ β)
variable [Fintype I] (geo : G.Growth V d) (v : 0 ≤ V)
variable (r : 0 < R) (b : 0 ≤ B) (c : 0 ≤ C)
  (u : ∀ x, Test x 4 (attenuate G β i) B f)
  (w : ∀ x, Test x 4 (attenuate G β i) B g)
  (m : ∀ y ∈ closedBall 0 R, |f y - g y| ≤ C * depthWeight G α a S i)
variable {J : Type} [Fintype J] {ρ : J → I} (o : Occupancy ρ D) (hD : 0 ≤ D)
  {Y Z : J → (I → ℝ) → ℝ}
variable {p₀ : (I → ℝ) → I → ℝ} {U U' : Fields I} {W W' : J → Fields I} {s t k₀ r₀ r₁ : ℕ}


def interiorPrice (V β B D : ℝ) (d : ℕ) :=
  stepCost V (β/4/4) (stepCost V (β/4) (siteCost V β B D d) d 6) d 4

include q v b in
theorem interior_nonneg (D : ℝ) (d : ℕ) : 0 ≤ interiorPrice V β B D d :=
  stepCost_nonneg v (by positivity)
    (stepCost_nonneg v (by positivity) (b.trans (le_max_left ..)) d 6) d 4

variable (z₀ : Split p₀ U W) (z₁ : Split p₀ U' W')
  (f₀ : ∀ x j r, Test x 8 (attenuate G β (ρ j)) B (W j r))
  (f₁ : ∀ x j r, Test x 8 (attenuate G β (ρ j)) B (W' j r))

include q geo v b o hD z₀ f₀

theorem Split.interior (j : J) (x : I → ℝ) :
    Tracked G (β/4/4/4) 4 2 (interiorPrice V β B D d) x U (W j) (ρ j) := by
  have l : B ≤ siteCost V β B D d := le_max_left ..
  have z : Tracked G (β/4) 8 0 (siteCost V β B D d) x U (W j) (ρ j) := by
    refine ⟨⟨b.trans l,?_⟩,?_⟩
    · intro s hs r _
      rw [Nat.eq_zero_of_le_zero hs,initial,z₀.together]
      exact (o.collect geo v q hD b (F := fun t => W t r) (fun t => f₀ x t r)).weaken
        le_rfl le_rfl (le_max_right ..)
    intro s hs r _
    rw [Nat.eq_zero_of_le_zero hs,seed]
    exact (f₀ x j r).weaken (by linarith) le_rfl l
  exact (z.advance geo v (by positivity)).advance geo v (by positivity)

include z₁ f₁ in
theorem Split.comparison :
    ComparedRoots G V (β/4/4/4) (interiorPrice V β B D d) D d p₀ ρ U W U' W' :=
  ⟨geo,v,by positivity,interior_nonneg q v b D d,o,hD,z₀,z₁,
    fun s hs r hr j x => (z₀.interior q geo v b o hD f₀ j x).one s hs r hr,
    fun s hs r hr j x => (z₁.interior q geo v b o hD f₁ j x).one s hs r hr⟩

end KSVacuum.Perturbed.Variance.Roots
