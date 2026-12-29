import KSVacuum.VarianceRootLabelledHeatSlope

/-!
# Uniform order budget for all mixed jets needed by the quartic output
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A] [Fintype J]
  {G : Hessian.Grid I} {c : A → I} {ρ : J → I} {i j : I} {M : Set I}
  {α β B C D V L : ℝ} {s n r d : ℕ} {T Y : (A → ℝ) → (J → ℝ) → ℝ}
  (p : 0 < β) (l : β < α)
variable {Ω : Type} {τ : Ω → I}
    {U : (A → ℝ) → Fields J} {W : (A → ℝ) → Ω → Fields J}
    {P : (J → ℝ) → J → ℝ}
variable [Fintype I] [Fintype Ω]
  (a : Packed G ρ V D s) (e : Packed G τ V L s)
  (q : ∀ᶠ y in 𝓝 0, Split P (U y) (W y)) (b : 0 ≤ B)
  (k : 2*β < α)

/-- Spend a fraction of the remaining strict exponent margin at each
contraction. The sole factor two comes from anchoring the initial gradient. -/
def heatLayerPrice (V D L α β B : ℝ) (s : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => startHeatPrice V L α β B s
  | d+1, n =>
    let γ := β + (α-2*β)/4
    heatStepPrice V D (γ-β) (heatLayerPrice V D L α γ B s d (n+2)) s n
termination_by d _ => d

attribute [local irreducible] heatStepPrice startHeatPrice

include p a e q b k in
theorem heat_layers (hd : d ≤ 3)
    (h : ∀ j, ∀ r ≤ 3, Labelled G (Sum.elim ρ c) α (n+2*d+1) B 0 (τ j) ∅
      (mix (fun y => W y j r))) :
    HeatLayer G c ρ τ β n d (heatLayerPrice V D L α β B s d n) U W := by
  induction d generalizing n β with
  | zero =>
    rw [heatLayerPrice]
    exact HeatLayer.start p q k e b h
  | succ d ih =>
    let γ := β + (α-2*β)/4
    have t : β < γ := by unfold γ; linarith
    have m : 2*γ < α := by unfold γ; linarith
    rw [show n+2*(d+1)+1 = n+2+2*d+1 by omega] at h
    have z := ih (p.trans t) m (by omega) h
    rw [heatLayerPrice]
    exact z.advance p t a hd q

end KSVacuum.Perturbed.Variance.Roots
