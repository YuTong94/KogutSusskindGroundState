import KSVacuum.VarianceRootLabelledMorse
import KSVacuum.VarianceRootLabelledGraph

/-!
# The minimizing graph and radial recentering at any smaller fixed rate
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I A J : Type} [Fintype A] [Fintype J] [DecidableEq J]
    {G : Hessian.Grid I} {c : A → I} {ρ : J → I} {n r s : ℕ}
    {α β B C D L V R : ℝ} {T : (A → ℝ) → (J → ℝ) → ℝ}
variable [Fintype I] (p : 0 < β) (l : β < α)
    (a : Packed G ρ V D s) (u : Packed G c V L s)

/-- Input estimates at the flat field, including the price of the actual
stationary graph, and the resolvent of the prescribed two-tensor. -/
structure MorseJet (G : Hessian.Grid I) (c : A → I) (ρ : J → I) (α : ℝ)
    (n : ℕ) (B C R : ℝ) (T : (A → ℝ) → (J → ℝ) → ℝ) : Prop where
  smooth : MorseGerm R T
  price : 0 ≤ B
  green : GreenAt G ρ α C (mix (fun y => matrix (T y)) 0)
  stationary : Positioned G c ρ α n B 0 (mixedMin R T)
  hessian : KernelJet G (Sum.elim ρ c) ρ α n B 0 ∅ (mix (fun y => matrix (T y)))

def shiftJetPrice (V L δ B : ℝ) (s n : ℕ) :=
  max (chainPrice V L δ B 1 s n + 1) 1

theorem shiftJet_nonneg (V L δ B : ℝ) (s n : ℕ) : 0 ≤ shiftJetPrice V L δ B s n :=
  zero_le_one.trans (le_max_right ..)

namespace MorseJet
variable (h : MorseJet G c ρ α n B C R T)
include h

omit [Fintype I] in
theorem shrink (r₀ : r ≤ n) : MorseJet G c ρ α r B C R T :=
  ⟨h.smooth,h.price,h.green,h.stationary.shrink r₀,h.hessian.shrink r₀⟩

omit [Fintype I] in
theorem mean_green : GreenAt G ρ α C (meanMatrix R T 0) :=
  (meanMatrix_zero h.smooth.centered).symm ▸ h.green

include p l u in
theorem shift {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Positioned G (Sum.elim ρ c) (Sum.elim ρ c) β n (shiftJetPrice V L (α-β) B s n)
      0 (radialSite R T t) := by
  have y : Positioned G (Sum.elim ρ c) c α n 1 0 (fun y => y ∘ Sum.inr) :=
    Positioned.restriction G (Sum.elim ρ c) Sum.inr α n
  have z : Positioned G (Sum.elim ρ c) ρ β n 1 0 (fun y => y ∘ Sum.inl) :=
    Positioned.restriction G (Sum.elim ρ c) Sum.inl β n
  have d : |t| * (1:ℝ) ≤ 1 := by rw [mul_one,abs_of_nonneg ht.1]; exact ht.2
  have w := h.stationary.compose p l u zero_le_one y
  exact (w.add ((z.scale t).enlarge d)).both (y.reduce l.le)

end MorseJet

end KSVacuum.Perturbed.Variance.Roots
