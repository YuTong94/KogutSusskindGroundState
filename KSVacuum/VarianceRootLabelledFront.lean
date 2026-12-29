import KSVacuum.VarianceRootLabelledPrincipal

/-!
# Free differential of the forward chart with a fixed spatial rate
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

def forwardJetPrice (V D L δ B C : ℝ) (s n : ℕ) :=
  linkPrice V D (δ/2) (principalJetPrice V D L (δ/2) B C s n) 1 s n

attribute [local irreducible] meanJetPrice

omit [DecidableEq J] [Fintype A] in
include a in
theorem Packed.principalJet_nonneg (b : 0 ≤ B) (m : 0 ≤ C) {δ : ℝ} (k : 0 < δ)
    (L : ℝ) (n : ℕ) : 0 ≤ principalJetPrice V D L δ B C s n :=
  a.greenSquare_nonneg (meanJet_nonneg b ..) m (half_pos k) n

omit [DecidableEq J] [Fintype A] in
include a in
theorem Packed.logarithmJet_nonneg (b : 0 ≤ B) (m : 0 ≤ C) {δ : ℝ} (k : 0 < δ)
    (L : ℝ) (n : ℕ) : 0 ≤ logarithmJetPrice V D L δ B C s n :=
  a.greenLog_nonneg (meanJet_nonneg b ..) m (half_pos k) n

omit [DecidableEq J] [Fintype A] in
include a in
theorem Packed.forwardJet_nonneg (b : 0 ≤ B) (m : 0 ≤ C) {δ : ℝ} (k : 0 < δ)
    (L : ℝ) (n : ℕ) : 0 ≤ forwardJetPrice V D L δ B C s n :=
  a.link_nonneg (half_pos k) (a.principalJet_nonneg b m (half_pos k) L n) zero_le_one n

theorem inversePrincipalJet_nonneg (m : 0 ≤ C) (V D L δ B : ℝ) (s n : ℕ) :
    0 ≤ inversePrincipalJetPrice V D L δ B C s n := greenRoot_nonneg m ..

namespace MorseJet
include p l a u

attribute [local irreducible] principalJetPrice

theorem forward (h : MorseJet G c ρ α n B C R T) :
    Positioned G (Sum.elim ρ c) ρ β n (forwardJetPrice V D L (α-β) B C s n)
      0 (forwardMap R T) := by
  let γ := β + (α-β)/2
  have k : β < γ := by unfold γ; linarith
  have m : γ < α := by unfold γ; linarith
  have z : Positioned G (Sum.elim ρ c) ρ γ n 1 0 (fun y => y ∘ Sum.inl) :=
    Positioned.restriction G (Sum.elim ρ c) Sum.inl γ n
  have d := (h.principal (p.trans k) m a u).act p k a
    (a.principalJet_nonneg h.price h.green.price (sub_pos.mpr m) L n) zero_le_one z
  rw [show γ-β = (α-β)/2 by unfold γ; ring,show α-γ = (α-β)/2 by unfold γ; ring] at d
  exact d

theorem differential (h : MorseJet G c ρ α (n+1) B C R T) :
    KernelJet G (Sum.elim ρ c) ρ β n (forwardJetPrice V D L (α-β) B C s (n+1))
      0 ∅ (forwardJac R T) :=
  (h.forward p l a u).jacobian_slice

end MorseJet

end KSVacuum.Perturbed.Variance.Roots
