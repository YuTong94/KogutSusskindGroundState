import KSVacuum.VarianceRootAdvance

/-!
# Uniform bounds for the final rooted cells of every retained order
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
variable {I : Type} [Fintype I] {x : I → ℝ} {T : E → (I → ℝ) → ℝ}
variable {G : Hessian.Grid I} {α β V R : ℝ} {d : ℕ}
  {a b : E × (I → ℝ)} {i j : I} (geo : G.Growth V d) (v₀ : 0 ≤ V) (p₀ : 0 < α)
  (hr : 0 < R) (l : b ∈ closedBall a (R/2)) (m : 0 ≤ B)
variable {J : Type} [Fintype J] {ρ : J → I} {p₁ : (I → ℝ) → I → ℝ}
  {U : E → Fields I} {W : E → J → Fields I} {s t : ℕ}
variable (a₀ : Around G V α B D R d p₁ ρ a U W) (h : Layers a R t K U W)
  {j₀ : J} (e : s ≤ t) (q : s+r ≤ 3)


def mixedRootPrice (V α B D R : ℝ) (d : ℕ) (K : ℕ → ℝ) :=
  let K₁ := layerPrice V α B D R d K
  let K₂ := layerPrice V α B D (R/2) d K₁
  fourPrice (layerPrice V α B D (R/2/2) d K₂)

attribute [local irreducible] layerPrice fourPrice

namespace Around
variable (start : ∀ y ∈ closedBall a R, ∀ j, ∀ r ≤ 3,
  Costed K y (fun y => W y.1 j r y.2))

omit [Fintype J] in
theorem initial (m : ∀ y ∈ closedBall a R, ∀ j, ∀ r ≤ 3,
    Costed K y (fun y => W y.1 j r y.2)) : Layers a R 0 K U W := by
  intro y hy s hs r hr j
  simp only [Nat.eq_zero_of_le_zero hs,seed]
  exact m y hy j r (by omega)

include a₀ start in
theorem final_part (j : J) (hr : r ≤ 3) :
    Costed (mixedRootPrice V α B D R d K) a
      (fun y => part (U y.1) (W y.1 j) r y.2) := by
  have f₁ := a₀.step (initial (U := U) start)
  have f₂ := a₀.smaller.step f₁
  have f₃ := a₀.smaller.smaller.step f₂
  have w : a ∈ closedBall a (R/2/2/2) := mem_closedBall_self (by have := a₀.radius; positivity)
  exact cost_four (f := fun s (y : E × (I → ℝ)) => portion (U y.1) (W y.1 j) s (r-s) y.2) hr
    (fun s hs => by
      rw [mem_range] at hs
      exact f₃ a w s (by omega) _ (by omega) j)

theorem at_origin (m : Around G V α B D R d p₁ ρ (z,0) U W)
    (f : ∀ y ∈ closedBall (z,0) R, ∀ j, ∀ r ≤ 3, Costed K y (fun y => W y.1 j r y.2))
    (j : J) (hr : r ≤ 3) :
    Costed (mixedRootPrice V α B D R d K) z (fun y => part (U y) (W y j) r 0) :=
  Costed.pre (x := z) (ContinuousLinearMap.inl ℝ E (I → ℝ))
    (m.final_part f j hr) (ContinuousLinearMap.norm_inl_le_one ..)

end Around

end KSVacuum.Perturbed.Variance.Roots
