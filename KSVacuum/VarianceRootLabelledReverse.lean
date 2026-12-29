import KSVacuum.VarianceRootLabelledBackward
import KSVacuum.VarianceRootLabelledFront

/-!
# Uniform fixed-rate jets of the inverse Morse chart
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

def reverseJetPrice (V D L δ B C : ℝ) (s n : ℕ) :=
  graphPrice V D (D+L) (δ/3)
    (chainPrice V (D+L) (δ/3) (forwardJetPrice V D L (δ/3) B C s n) 1 s n + 1)
    (inversePrincipalJetPrice V D L (δ/3) B C s n) s n

attribute [local irreducible] forwardJetPrice inversePrincipalJetPrice

namespace MorseJet
include p l a u

theorem reverse (h : MorseJet G c ρ α n B C R T) :
    Positioned G (Sum.elim ρ c) ρ β n (reverseJetPrice V D L (α-β) B C s n)
      0 (reverseMap R T) := by
  let γ := β + (α-β)/3
  let θ := β + 2*((α-β)/3)
  have k : β < γ := by unfold γ; linarith
  have m : γ < θ := by unfold γ θ; linarith
  have r : θ < α := by unfold θ; linarith
  have t := (h.forward ((p.trans k).trans m) r a u).reverseConstraint (p.trans k) m a u
  have w := (h.inversePrincipal ((p.trans k).trans m) r a u).reduce m.le
  have e := reverseConstraint_jacobian (t.smooth.differentiableAt (by simp))
  have f := a.forwardJet_nonneg h.price h.green.price (sub_pos.mpr r) L n
  have b := add_nonneg (f.trans (chain_floor V (D+L) (θ-γ) _ 1 s n)) zero_le_one
  have v := inversePrincipalJet_nonneg h.green.price V D L (α-θ) B s n
  have y := t.implicit_graph p k a (a.both u) b v
    (by rw [e]; exact h.smooth.tangent_unit)
    (by rw [e,h.smooth.tangent]; exact w.value)
    h.smooth.inverse h.smooth.origin h.smooth.reverseConstraint_zero
  rw [show γ-β = (α-β)/3 by unfold γ; ring,show θ-γ = (α-β)/3 by unfold θ γ; ring,
    show α-θ = (α-β)/3 by unfold θ; ring] at y
  exact y

theorem substitute (h : MorseJet G c ρ α n B C R T) :
    Positioned G (Sum.elim ρ c) (Sum.elim ρ c) β n
      (max (reverseJetPrice V D L (α-β) B C s n) 1) 0 (substituteFree (reverseMap R T)) := by
  have y : Positioned G (Sum.elim ρ c) c β n 1 0 (fun y => y ∘ Sum.inr) :=
    Positioned.restriction G (Sum.elim ρ c) Sum.inr β n
  exact (h.reverse p l a u).both y

end MorseJet

omit [Fintype I] in
theorem MorseGerm.substitute_zero (h : MorseGerm R T) : substituteFree (reverseMap R T) 0 = 0 := by
  funext i
  cases i <;> simp [substituteFree,h.origin]

end KSVacuum.Perturbed.Variance.Roots
