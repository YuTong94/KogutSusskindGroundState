import KSVacuum.VarianceRootPrices

/-!
# Mixed derivatives of free Laplacians and the ordered gradient contractions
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

variable {J : Type} [Fintype J] {ρ : J → I} (o : Occupancy ρ D) (m₀ : 0 ≤ D)
  (h : ∀ n, 0 ≤ K n) (u₀ : ∀ n, 0 ≤ L n)
  {U : E → (I → ℝ) → ℝ}

def GradientPrices (G : Hessian.Grid I) (α : ℝ) (K : ℕ → ℝ)
    (b : E × (I → ℝ)) (i : I) (T : E → (I → ℝ) → ℝ) :=
  ∀ j, Costed (weightedCost G α K i j) b (fun y => grad j (T y.1) y.2)

include geo v₀ p₀ h

theorem priced_laplacian (g₀ : GradientPrices G α K b i T) :
    Costed (tracedPrice V α d K) b (fun y => lap (T y.1) y.2) := by
  have q := Costed.finsetSum
    (f := fun j (y : E × (I → ℝ)) => grad j (grad j (T y.1)) y.2)
    (K := fun j n => weightedCost G α K i j (n+1)) univ
    (fun j _ => cost_gradient (T := fun x => grad j (T x)) (g₀ j) j)
  exact q.mono fun n => weighted_shell geo v₀ p₀ h i (n+1)

include o m₀ in
theorem priced_collect {L₀ : J → E → (I → ℝ) → ℝ}
    (g₀ : ∀ i, GradientPrices G α K b (ρ i) (L₀ i))
    (s : ∀ᶠ y in 𝓝 b, ∀ j, grad j (U y.1) y.2 = ∑ i, grad j (L₀ i y.1) y.2)
    (j : I) : Costed (collectedPrice V α D d K) b (fun y => grad j (U y.1) y.2) := by
  have q := Costed.finsetSum
    (f := fun i (y : E × (I → ℝ)) => grad j (L₀ i y.1) y.2)
    (K := fun i => weightedCost G α K (ρ i) j) univ (fun i _ => g₀ i j)
  exact (q.mono (collected_shell geo v₀ p₀ o m₀ h j)).replace (s.mono fun _ hy => hy j)

include u₀ in
theorem priced_join (g₀ : GradientPrices G α K b i T)
    (g₁ : ∀ j, Costed L b (fun y => grad j (U y.1) y.2)) :
    Costed (pairedPrice V α d K L) b (fun y => join (T y.1) (U y.1) y.2) := by
  have q := Costed.finsetSum
    (f := fun j (y : E × (I → ℝ)) => grad j (T y.1) y.2 * grad j (U y.1) y.2)
    (K := fun j => mixedProduct (weightedCost G α K i j) L) univ
    (fun j _ => (g₀ j).mul (g₁ j))
  exact q.mono (paired_shell geo v₀ p₀ h u₀ i)

end KSVacuum.Perturbed.Variance.Roots
