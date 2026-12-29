import KSVacuum.VarianceRootLabelledDiagonal
import KSVacuum.VarianceRootPull

/-!
# Raw sources, stationary shifts and three-colour determinant blocks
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

def sourceShiftPrice (V D L δ B E : ℝ) (s n : ℕ) :=
  chainPrice V (D+L) (δ/2) E (shiftJetPrice V L (δ/2) B s n) s n

def branchJetPrice (V D L δ B C E : ℝ) (s n : ℕ) :=
  max (sourceShiftPrice V D L δ B E s n) (max (3*determinantJetPrice V D L δ B C s n) 0)

namespace MorseJet
include p l a u h

include w in
theorem source_shift (j : U) :
    Labelled G (Sum.elim ρ c) β n (sourceShiftPrice V D L (α-β) B E s n) 0
      (ρ (τ j)) ∅ (mix (fun y => Coordinates.shifted R (T y) (W y j r))) := by
  let γ := β + (α-β)/2
  have k : β < γ := by unfold γ; linarith
  have m : γ < α := by unfold γ; linarith
  have z : Labelled G (Sum.elim ρ c) γ n E (radialSite R T 1 0) (ρ (τ j)) ∅
      (mix (fun y => W y j r)) := by
    rw [radialSite_zero h.smooth.centered]
    exact (w j).reduce m.le
  have y := (h.shrink (Nat.le_succ n)).shift (p.trans k) m u (Set.right_mem_Icc.mpr zero_le_one)
  have d := z.compose p k (a.both u) (shiftJet_nonneg ..) y
  rw [show γ-β = (α-β)/2 by unfold γ; ring,show α-γ = (α-β)/2 by unfold γ; ring] at d
  apply d.congr
  filter_upwards with x
  rw [Function.comp_apply,radialSite,one_smul]
  rfl

include e in
theorem block (j : J) :
    Labelled G (Sum.elim ρ c) β n (3 * determinantJetPrice V D L (α-β) B C s n) 0
      (ρ (j,0)) ∅ (mix (fun y => diagBlock R (T y) j)) := by
  have z (b : Fin 3) := h.diagonal p l a u (j,b)
  have y := Labelled.uniform_sum
    (F := fun b x => diagonalLog (meanMatrix R T x) (forwardJac R T x) (j,b)) univ
    (fun b _ => (show Labelled G (Sum.elim ρ c) β n
      (determinantJetPrice V D L (α-β) B C s n) 0 (ρ (j,0)) ∅ _ by
        rw [← e j b]
        exact z b))
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at y
  exact y

include w e in
theorem branch_jet (j : U ⊕ J) :
    Labelled G (Sum.elim ρ c) β n (branchJetPrice V D L (α-β) B C E s n) 0
      (ρ (place τ j)) ∅ (mix (fun y => branch R (T y) (W y) j r)) := by
  cases j with
  | inl j => exact (h.source_shift p l a u w j).enlarge (le_max_left ..)
  | inr j =>
    by_cases t : r = 0
    · simp only [branch,Sum.elim_inr,ite_eq_left t]
      exact (h.block p l a u e j).enlarge ((le_max_left ..).trans (le_max_right ..))
    simp only [branch,Sum.elim_inr,ite_eq_right t]
    exact Labelled.zero.enlarge ((le_max_right ..).trans (le_max_right ..))

end MorseJet

end KSVacuum.Perturbed.Variance.Roots
