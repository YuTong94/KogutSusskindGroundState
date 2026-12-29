import KSVacuum.VarianceRootLabelledSlope

/-!
# Uniform spatial estimates for the jets of a flat implicit graph
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}
variable {ρ : J → I} {H K : (A → ℝ) → Mat J}
variable {F Y : (A → ℝ) → J → ℝ}
open Matrix
variable [Fintype J] {Q : ((J ⊕ A) → ℝ) → J → ℝ}
variable [DecidableEq J] [Fintype I] (p : 0 < β) (l : β < α)
    (a : Packed G ρ V D s) (t : Packed G c V L s) (b : 0 ≤ B) (v : 0 ≤ C)
    (d : (jacobianOn Sum.inl Q 0).det ≠ 0)
    (q : ∀ i j, |(jacobianOn Sum.inl Q 0)⁻¹ i j| ≤ C*attenuate G α (ρ i) (ρ j))

def graphPrice (V D L δ B C : ℝ) (s : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => chainPrice V (D+L) (δ/2) (slopePrice V D (δ/2) B C s n)
      (max (graphPrice V D L (δ/2) B C s n) 1) s n
termination_by n => n

omit [DecidableEq J] in
include a b v in
theorem Packed.graph_nonneg {δ : ℝ} (r : 0 < δ) (L : ℝ) (n : ℕ) :
    0 ≤ graphPrice V D L δ B C s n := by
  cases n with
  | zero => rw [graphPrice]
  | succ n =>
    rw [graphPrice]
    exact (a.slope_nonneg b v (half_pos r) n).trans (chain_floor ..)

attribute [local irreducible] slopePrice

include p l a t b v d q

/-- No shrinking neighbourhood estimates on the inverse are used. Only the
fixed matrix at zero and the equation's finite jet at zero enter the bound. -/
theorem Positioned.implicit_graph (h : Positioned G (Sum.elim ρ c) ρ α n B 0 Q)
    (e : ContDiffAt ℝ ∞ F 0) (z : F 0 = 0)
    (w : Q ∘ graphField F =ᶠ[𝓝 0] fun _ => 0) :
    Positioned G c ρ β n (graphPrice V D L (α-β) B C s n) 0 F := by
  have j : graphField F 0 = 0 := graphField_zero z
  have u : ContDiffAt ℝ ∞ Q (graphField F 0) := j.symm ▸ h.smooth
  have d' : (jacobianOn Sum.inl Q (graphField F 0)).det ≠ 0 := by rw [j]; exact d
  have f (β : ℝ) (i : J) : Labelled G c β 0 0 0 (ρ i) ∅ (fun y => F y i) :=
    Labelled.initial (contDiffAt_pi.mp e i) (by simp [z]) (by simp)
  induction n generalizing β with
  | zero =>
    rw [graphPrice]
    exact f β
  | succ n ih =>
    let γ := β + (α-β)/2
    have r : β < γ := by unfold γ; linarith
    have m : γ < α := by unfold γ; linarith
    have y := (ih (p.trans r) m (h.shrink (Nat.le_succ n))).graph
    intro i
    refine Labelled.assemble ((f β i).enlarge (a.graph_nonneg b v (sub_pos.mpr l) L (n+1))) ?_
    intro k
    have g := h.slope (p.trans r) m a b v d q i k
    have g' : Labelled G (Sum.elim ρ c) γ n (slopePrice V D (α-γ) B C s n) (graphField F 0)
        (ρ i) (insert (c k) ∅)
        (fun y => - ((jacobianOn Sum.inl Q y)⁻¹ *ᵥ vectorPartial (Sum.inr k : J ⊕ A) Q y) i) := by
      rw [j]
      exact g
    have l' := g'.compose p r (a.both t) (zero_le_one.trans (le_max_right ..)) y
    rw [show γ-β = (α-β)/2 by unfold γ; ring,
      show α-γ = (α-β)/2 by unfold γ; ring] at l'
    rw [graphPrice]
    exact l'.congr ((solve_partial u e w d' k).mono fun _ hy => congrFun hy i)

end KSVacuum.Perturbed.Variance.Roots
