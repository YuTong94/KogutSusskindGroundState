import KSVacuum.VarianceRootLabelledAverage

/-!
# Spatial rates for the spectral factors in the Morse transformation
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

def principalJetPrice (V D L δ B C : ℝ) (s n : ℕ) :=
  greenSquarePrice V D (δ/2) (meanJetPrice V D L (δ/2) B s n) C s n

def inversePrincipalJetPrice (V D L δ B C : ℝ) (s n : ℕ) :=
  greenRootPrice V D (δ/2) (meanJetPrice V D L (δ/2) B s n) C s n

def logarithmJetPrice (V D L δ B C : ℝ) (s n : ℕ) :=
  greenLogPrice V D (δ/2) (meanJetPrice V D L (δ/2) B s n) C s n

namespace MorseJet
variable (h : MorseJet G c ρ α n B C R T)
include p l a u h

attribute [local irreducible] meanJetPrice

theorem principal :
    KernelJet G (Sum.elim ρ c) ρ β n (principalJetPrice V D L (α-β) B C s n)
      0 ∅ (fun y => CFC.sqrt (meanMatrix R T y)) := by
  let γ := β + (α-β)/2
  have k : β < γ := by unfold γ; linarith
  have m : γ < α := by unfold γ; linarith
  have d := (h.mean_green.reduce m.le).square_root p k a (meanJet_nonneg h.price ..)
    (h.average (p.trans k) m a u) h.smooth.positive
  rw [show γ-β = (α-β)/2 by unfold γ; ring,show α-γ = (α-β)/2 by unfold γ; ring] at d
  exact d

theorem inversePrincipal :
    KernelJet G (Sum.elim ρ c) ρ β n (inversePrincipalJetPrice V D L (α-β) B C s n)
      0 ∅ (fun y => (CFC.sqrt (meanMatrix R T y))⁻¹) := by
  let γ := β + (α-β)/2
  have k : β < γ := by unfold γ; linarith
  have m : γ < α := by unfold γ; linarith
  have d := (h.mean_green.reduce m.le).inverse_root p k a (meanJet_nonneg h.price ..)
    (h.average (p.trans k) m a u) h.smooth.positive
  rw [show γ-β = (α-β)/2 by unfold γ; ring,show α-γ = (α-β)/2 by unfold γ; ring] at d
  exact d

theorem logarithm :
    KernelJet G (Sum.elim ρ c) ρ β n (logarithmJetPrice V D L (α-β) B C s n)
      0 ∅ (fun y => cfc log (meanMatrix R T y)) := by
  let γ := β + (α-β)/2
  have k : β < γ := by unfold γ; linarith
  have m : γ < α := by unfold γ; linarith
  have d := (h.mean_green.reduce m.le).logarithm p k a (meanJet_nonneg h.price ..)
    (h.average (p.trans k) m a u) h.smooth.positive
  rw [show γ-β = (α-β)/2 by unfold γ; ring,show α-γ = (α-β)/2 by unfold γ; ring] at d
  exact d

end MorseJet

end KSVacuum.Perturbed.Variance.Roots
