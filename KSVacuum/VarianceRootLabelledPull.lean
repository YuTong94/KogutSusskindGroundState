import KSVacuum.VarianceRootLabelledReverse
import KSVacuum.VarianceRootLabelledBranches

/-!
# The mixed jet of each actual truncated input at zero
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Perturbed.Radial
open scoped MatrixOrder
variable {I A J U : Type} [Fintype A] [Fintype J] [DecidableEq J] [Fintype I]
  {G : Hessian.Grid I} {c : A → I} {ρ : J × Fin 3 → I} {τ : U → J × Fin 3}
  {n r s k : ℕ} {α β B C D L V R E : ℝ} {T : (A → ℝ) → Space J → ℝ}
  {W : (A → ℝ) → U → Fields (J × Fin 3)}
  (p : 0 < β) (l : β < α) (a : Packed G ρ V D s) (u : Packed G c V L s)
  (h : MorseJet G c ρ α (n+1) B C R T) (e : ∀ j b, ρ (j,b) = ρ (j,0))
  (w : ∀ j, Labelled G (Sum.elim ρ c) α n E 0 (ρ (τ j)) ∅ (mix (fun y => W y j r)))

def pullJetPrice (V D L δ B C E : ℝ) (s n : ℕ) :=
  chainPrice V (D+L) (δ/2) (branchJetPrice V D L (δ/2) B C E s n)
    (max (reverseJetPrice V D L (δ/2) B C s n) 1) s n

theorem pullJet_nonneg (V D L δ B C E : ℝ) (s n : ℕ) :
    0 ≤ pullJetPrice V D L δ B C E s n :=
  ((le_max_right ..).trans (le_max_right ..)).trans (chain_floor ..)

omit [DecidableEq J] [Fintype I] [Fintype A] in
theorem truncate_mixed_near {d : ℝ} (hd : 0 < d) :
    ∀ᶠ y in 𝓝 (0 : ((J × Fin 3) ⊕ A) → ℝ), truncate d (y ∘ Sum.inl) = y ∘ Sum.inl := by
  have t : Tendsto (fun y : ((J × Fin 3) ⊕ A) → ℝ => y ∘ Sum.inl) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun y : ((J × Fin 3) ⊕ A) → ℝ => y ∘ Sum.inl) from
      continuous_pi fun i => continuous_apply (Sum.inl i)).tendsto _
  exact t.eventually (truncate_near hd 0 (by rw [norm_zero]; exact half_pos hd))

attribute [local irreducible] branchJetPrice reverseJetPrice

include p l a u h e w in
theorem MorseJet.pull_jet {V' α' c' M' : ℝ}
    (z : 0 < clipRadius V' α' c' M' R k) (j : U ⊕ J) :
    Labelled G (Sum.elim ρ c) β n (pullJetPrice V D L (α-β) B C E s n) 0
      (ρ (place τ j)) ∅ (mix (fun y => pull V' α' c' M' R k (T y) (W y) j r)) := by
  let γ := β + (α-β)/2
  have t : β < γ := by unfold γ; linarith
  have m : γ < α := by unfold γ; linarith
  have f := h.branch_jet (p.trans t) m a u e w j
  have d := (h.shrink (Nat.le_succ n)).substitute (p.trans t) m a u
  have g : Labelled G (Sum.elim ρ c) γ n (branchJetPrice V D L (α-γ) B C E s n)
      (substituteFree (reverseMap R T) 0) (ρ (place τ j)) ∅
      (mix (fun y => branch R (T y) (W y) j r)) := by
    rw [h.smooth.substitute_zero]
    exact f
  have y := g.compose p t (a.both u) (zero_le_one.trans (le_max_right ..)) d
  rw [show γ-β = (α-β)/2 by unfold γ; ring,show α-γ = (α-β)/2 by unfold γ; ring] at y
  apply y.congr
  filter_upwards [truncate_mixed_near (A := A) (J := J) z] with x hx
  simp only [mix,pull,Function.comp_apply,hx]
  rfl

end KSVacuum.Perturbed.Variance.Roots
