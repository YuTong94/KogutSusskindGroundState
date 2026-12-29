import KSVacuum.VarianceRootLabelledHeatLayers
import KSVacuum.VarianceRootPolynomial
import KSVacuum.VarianceRootLabelledGraph

/-!
# Evaluation of the finite rooted polynomial on the zero free-field slice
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

def parentSlice (J : Type) (y : A → ℝ) := Sum.elim (0 : J → ℝ) y

omit [Fintype A] [Fintype J] in
theorem parentSlice_zero : parentSlice J (0 : A → ℝ) = 0 := by
  funext i
  cases i <;> rfl

omit [Fintype J] in
theorem Positioned.parentSlice_map (G : Hessian.Grid I) (c : A → I) (ρ : J → I)
    (α : ℝ) (n : ℕ) :
    Positioned G c (Sum.elim ρ c) α n 1 0 (parentSlice J) := by
  have t : Positioned G c ρ α n 1 0 (fun _ => 0) :=
    fun _ => Labelled.zero.enlarge zero_le_one
  exact (t.both (Positioned.identity G c α n)).enlarge (max_le le_rfl le_rfl)

namespace HeatLayer
variable (h : HeatLayer G c ρ τ α n 3 B U W)
include h

theorem polynomial (hr : r ≤ 3) (j : Ω) :
    Labelled G (Sum.elim ρ c) α n (4*B) 0 (τ j) ∅
      (mix (fun y => part (U y) (W y j) r)) := by
  apply Labelled.four (f := fun t => mix (fun y => portion (U y) (W y j) t (r-t))) hr h.price
  intro t ht
  rw [mem_range] at ht
  exact h.root t (by omega) (r-t) (by omega) j

include p l in
theorem parent [Fintype I] (a : Packed G (Sum.elim ρ c) V D s)
    (hr : r ≤ 3) (j : Ω) :
    Labelled G c β n (chainPrice V D (α-β) (4*B) 1 s n) 0 (τ j) ∅
      (fun y => part (U y) (W y j) r 0) := by
  have z : Labelled G (Sum.elim ρ c) α n (4*B) (parentSlice J (0 : A → ℝ))
      (τ j) ∅ (mix (fun y => part (U y) (W y j) r)) := by
    rw [parentSlice_zero]
    exact h.polynomial hr j
  have t := z.compose (F := parentSlice J) p l a zero_le_one (Positioned.parentSlice_map G c ρ α n)
  exact t

end HeatLayer

end KSVacuum.Perturbed.Variance.Roots
