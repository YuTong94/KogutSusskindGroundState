import KSVacuum.VarianceRootLabelledCurve
import KSVacuum.VarianceRootLabelledFront

/-!
# The individual logarithmic Jacobian entries retain their own anchor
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

def segmentJetPrice (V D L δ B C : ℝ) (s n : ℕ) :=
  max (principalJetPrice V D L δ B C s n) (forwardJetPrice V D L δ B C s (n+1))

def determinantJetPrice (V D L δ B C : ℝ) (s n : ℕ) :=
  |(1:ℝ)/2| * logarithmJetPrice V D L δ B C s n +
    correctionJetPrice V D (δ/2) (segmentJetPrice V D L (δ/2) B C s n)
      (inversePrincipalJetPrice V D L (δ/2) B C s n) s n

attribute [local irreducible] principalJetPrice forwardJetPrice inversePrincipalJetPrice
  logarithmJetPrice correctionJetPrice

omit [DecidableEq J] [Fintype A] in
include a in
theorem Packed.segmentJet_nonneg (b : 0 ≤ B) (m : 0 ≤ C) {δ : ℝ} (k : 0 < δ)
    (L : ℝ) (n : ℕ) : 0 ≤ segmentJetPrice V D L δ B C s n :=
  (a.principalJet_nonneg b m k L n).trans (le_max_left ..)

namespace MorseJet
include p l a u

theorem diagonal (h : MorseJet G c ρ α (n+1) B C R T) (i : J) :
    Labelled G (Sum.elim ρ c) β n (determinantJetPrice V D L (α-β) B C s n)
      0 (ρ i) ∅ (fun y => diagonalLog (meanMatrix R T y) (forwardJac R T y) i) := by
  let γ := β + (α-β)/2
  have k : β < γ := by unfold γ; linarith
  have m : γ < α := by unfold γ; linarith
  have e := h.shrink (Nat.le_succ n)
  have d := ((e.logarithm p l a u) i i).scale (1/2:ℝ)
  have z := e.inversePrincipal (p.trans k) m a u
  have r := (e.principal (p.trans k) m a u).enlarge
    (le_max_left _ (forwardJetPrice V D L (α-γ) B C s (n+1)))
  have y := (h.differential (p.trans k) m a u).enlarge
    (le_max_right (principalJetPrice V D L (α-γ) B C s n) _)
  have w := r.correction p k a (a.segmentJet_nonneg h.price h.green.price (sub_pos.mpr m) L n)
    (inversePrincipalJet_nonneg h.green.price ..) y h.smooth.tangent z.value h.smooth.segment
  rw [show γ-β = (α-β)/2 by unfold γ; ring,show α-γ = (α-β)/2 by unfold γ; ring] at w
  exact (d.add (w i i)).forget (Set.empty_subset _)

end MorseJet

end KSVacuum.Perturbed.Variance.Roots
