import KSVacuum.VarianceRootContracts

/-!
# Following the mixed derivative costs through each variance layer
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


structure Around (G : Hessian.Grid I) (V α B D R : ℝ) (d : ℕ)
    (p : (I → ℝ) → I → ℝ) (ρ : J → I) (a : E × (I → ℝ))
    (U : E → Fields I) (W : E → J → Fields I) : Prop where
  geometry : G.Growth V d
  volume : 0 ≤ V
  decay : 0 < α
  price : 0 ≤ B
  size : 0 ≤ D
  occupancy : Occupancy ρ D
  radius : 0 < R
  split : ∀ y ∈ closedBall a R, Split p (U y.1) (W y.1)
  free : ∀ y ∈ closedBall a R, ∀ j, ∀ r ≤ 3,
    Test y.2 8 (attenuate G α (ρ j)) B (W y.1 j r)

def Layers (a : E × (I → ℝ)) (R : ℝ) (t : ℕ) (K : ℕ → ℝ)
    (U : E → Fields I) (W : E → J → Fields I) :=
  ∀ b ∈ closedBall a R, ∀ s ≤ t, ∀ r, s+r ≤ 3 → ∀ j,
    Costed K b (fun y => portion (U y.1) (W y.1 j) s r y.2)

def layerGradient (V α B D R : ℝ) (d : ℕ) (K : ℕ → ℝ) :=
  gradientCost |perRoot V α B D d 2| R K

def layerCollected (V α B D R : ℝ) (d : ℕ) (K : ℕ → ℝ) :=
  collectedPrice V (decayRate α) D d (layerGradient V α B D R d K)

variable (a₀ : Around G V α B D R d p₁ ρ a U W) (h : Layers a R t K U W)
  {j₀ : J} (e : s ≤ t) (q : s+r ≤ 3)

namespace Around
include a₀

omit [NormedSpace ℝ E] in
theorem smaller : Around G V α B D (R/2) d p₁ ρ a U W :=
  let w := closedBall_subset_closedBall (half_le_self a₀.radius.le) (x := a)
  { a₀ with
    radius := half_pos a₀.radius
    split := fun y hy => a₀.split y (w hy)
    free := fun y hy => a₀.free y (w hy) }

omit [NormedSpace ℝ E] in
theorem rate : 0 < decayRate α := by have := a₀.decay; unfold decayRate; positivity

omit [NormedSpace ℝ E] in
theorem layer_nonneg (K : ℕ → ℝ) (n : ℕ) : 0 ≤ layerGradient V α B D R d K n :=
  gradient_nonneg a₀.radius (abs_nonneg _) _ _

omit [NormedSpace ℝ E] in
theorem collection_nonneg (K : ℕ → ℝ) (n : ℕ) : 0 ≤ layerCollected V α B D R d K n :=
  collected_nonneg a₀.volume a₀.rate a₀.size (a₀.layer_nonneg K) _ _

include h l e q

theorem gradient (j : J) :
    GradientPrices G (decayRate α) (layerGradient V α B D R d K) b (ρ j)
      (fun z => portion (U z) (W z j) s r) := by
  intro i
  apply localized_gradient a₀.rate a₀.radius l (abs_nonneg _)
    (T := fun z => portion (U z) (W z j) s r)
    (K := K) (B := |perRoot V α B D d 2|) (i := ρ j)
    (fun y hy => h y hy s e r q j)
  intro y hy
  have d₀ := (a₀.split y hy).tracked a₀.geometry a₀.volume a₀.decay a₀.occupancy
    a₀.size a₀.price (n := 2) (a₀.free y hy) j
  exact ((d₀.one s (by omega) r q).charged i).value.trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)

theorem collect (i : I) : Costed (layerCollected V α B D R d K) b
    (fun y => grad i (coeff (U y.1) s r) y.2) := by
  apply priced_collect a₀.geometry a₀.volume a₀.rate a₀.occupancy a₀.size (a₀.layer_nonneg K)
    (L₀ := fun j z => portion (U z) (W z j) s r)
    (U := fun z => coeff (U z) s r) (a₀.gradient l h e q) _ i
  have o : b ∈ ball a R :=
    mem_ball.mpr ((mem_closedBall.mp l).trans_lt (half_lt_self a₀.radius))
  filter_upwards [closedBall_mem_nhds_of_mem o] with y hy
  intro j
  have v := a₀.split y hy
  rw [v.components,grad_sum (F := fun k => portion (U y.1) (W y.1 k) s r)
    (fun k _ => v.regular k s r)]

end Around

end KSVacuum.Perturbed.Variance.Roots
