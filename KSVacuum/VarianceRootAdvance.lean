import KSVacuum.VarianceRootLayers

/-!
# One step of the uniform parent derivative recurrence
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


def fourPrice (K : ℕ → ℝ) (n : ℕ) := 4 * |K n|

theorem cost_four {f : ℕ → E → F} (u : r ≤ 3) (h : ∀ i ∈ range (r+1), Costed K z (f i)) :
    Costed (fourPrice K) z (fun y => ∑ i ∈ range (r+1), f i y) := by
  apply (Costed.finsetBound (f := f) _ h).mono
  intro n
  have v : ((range (r+1)).card : ℝ) ≤ 4 := by
    rw [card_range]
    exact_mod_cast show r+1 ≤ 4 by omega
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
    (mul_le_mul_of_nonneg_right v (abs_nonneg _))

def layerTrace (V α B D R : ℝ) (d : ℕ) (K : ℕ → ℝ) :=
  tracedPrice V (decayRate α) d (layerGradient V α B D R d K)

def layerPair (V α B D R : ℝ) (d : ℕ) (K : ℕ → ℝ) :=
  pairedPrice V (decayRate α) d (layerGradient V α B D R d K) (layerCollected V α B D R d K)

def layerPrice (V α B D R : ℝ) (d : ℕ) (K : ℕ → ℝ) (n : ℕ) :=
  max (K n) (layerTrace V α B D R d K n + fourPrice (fourPrice (layerPair V α B D R d K)) n)

attribute [local irreducible] layerGradient layerCollected tracedPrice pairedPrice

namespace Around

include a₀ h l in
theorem pairs (v : t+1+r ≤ 3) (j : J) :
    Costed (fourPrice (fourPrice (layerPair V α B D R d K))) b
      (fun y => ∑ k ∈ range (t+1), ∑ c ∈ range (r+1),
        join (portion (U y.1) (W y.1 j) (min k t) c) (coeff (U y.1) (t-k) (r-c)) y.2) := by
  apply cost_four (by omega)
  intro k hk
  rw [mem_range] at hk
  apply cost_four (by omega)
  intro c hc
  rw [mem_range] at hc
  exact priced_join a₀.geometry a₀.volume a₀.rate (a₀.layer_nonneg K) (a₀.collection_nonneg K)
    (T := fun x => portion (U x) (W x j) (min k t) c)
    (U := fun x => coeff (U x) (t-k) (r-c))
    (a₀.gradient l h (min_le_right ..) (by omega) j)
    (a₀.collect l h (by omega) (by omega))

include a₀ h in
theorem step : Layers a (R/2) (t+1) (layerPrice V α B D R d K) U W := by
  intro y hy s hs r hr j
  rcases Nat.eq_or_lt_of_le hs with h₀|h₀
  · subst s
    have g := a₀.gradient hy h (s := t) (r := r) le_rfl (by omega) j
    have f := priced_laplacian a₀.geometry a₀.volume a₀.rate (a₀.layer_nonneg K) g
    have w := f.sub (a₀.pairs hy h hr j)
    have l : |(2*((t:ℝ)+1))⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity),inv_le_one₀ (by positivity)]
      linarith [(Nat.cast_nonneg (α := ℝ) t)]
    simp only [portion,div_eq_inv_mul]
    exact (w.smul _ l).mono fun n => (one_mul _).le.trans (le_max_right ..)
  exact (h y (closedBall_subset_closedBall (half_le_self a₀.radius.le) hy) s
    (by omega) r hr j).mono fun _ => le_max_left ..

end Around

end KSVacuum.Perturbed.Variance.Roots
