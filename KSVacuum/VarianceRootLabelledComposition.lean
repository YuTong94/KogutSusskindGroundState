import KSVacuum.VarianceRootLabelledChain

/-!
# Any prescribed strict rate survives nonlinear substitution of mixed jets
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}
variable {w : I → ℝ} {K : ℝ} (p : 0 < β) (l : β < α)
variable [Fintype I] [Fintype J] {ρ : J → I}
variable {F : (A → ℝ) → J → ℝ} {φ : (J → ℝ) → ℝ}
  (a : Packed G ρ V D s) (v : 0 ≤ C)

attribute [local irreducible] linkPrice
include p l a v

theorem Labelled.compose (h : Labelled G ρ α n B (F x) i M φ)
    (u : Positioned G c ρ α n C x F) :
    Labelled G c β n (chainPrice V D (α-β) B C s n) x i M (φ ∘ F) := by
  induction n generalizing β φ M with
  | zero =>
    rw [chainPrice]
    exact (h.reduce l.le).pre_mark u.smooth
  | succ n ih =>
    have w := h.price.trans (chain_floor V D ((α-β)/2) B C s n)
    let γ := β + (α-β)/2
    have k : β < γ := by unfold γ; linarith
    have m : γ < α := by unfold γ; linarith
    have f (j : J) : Labelled G c γ n (chainPrice V D ((α-β)/2) B C s n) x i
        (insert (ρ j) M) (grad j φ ∘ F) := by
      rw [show (α-β)/2 = α-γ by unfold γ; ring]
      exact ih (p.trans k) m (h.derivative j) (u.shrink (Nat.le_succ n))
    refine Labelled.assemble
      (((h.reduce l.le).pre_mark u.smooth).enlarge (chain_floor ..)) ?_
    intro j
    apply Labelled.congr _ (grad_composite h.smooth u.smooth j)
    have z := a.attach p k w v f
      (fun i => ((u i).derivative j).reduce m.le)
    rw [show γ-β = (α-β)/2 by unfold γ; ring,
      show M ∪ insert (c j) ∅ = insert (c j) M by simp] at z
    rw [chainPrice]
    exact z.enlarge (le_max_right ..)

theorem Positioned.compose {U : Type} {τ : U → I} {Y : (J → ℝ) → U → ℝ}
    (h : Positioned G ρ τ α n B (F x) Y) (u : Positioned G c ρ α n C x F) :
    Positioned G c τ β n (chainPrice V D (α-β) B C s n) x (Y ∘ F) :=
  fun i => (h i).compose p l a v u

end KSVacuum.Perturbed.Variance.Roots
