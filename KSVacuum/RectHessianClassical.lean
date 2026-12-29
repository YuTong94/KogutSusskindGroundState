import KSVacuum.RectHessianLinear
import KSVacuum.RectHessianForms

/-!
# The complete interpolated classical action and all positive-order counterterms
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  {F H₀ : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c γ K σ z A : ℝ}
  {D : Responses g f c} {H : Entries} (s : Series.Admissible H α A) (p : 0 < α)
  (a : Assignment D γ J K) (lγ : 0 < γ) (q : Bounds w r C)

theorem tensor_nonneg {S : Coefficient d} (b : Controlled S α B) : 0 ≤ B :=
  (tsum_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans (b 0).2

def higherCost (k r : ℕ) (α C A : ℝ) :=
  ∑ i ∈ Icc 3 10, termCost k r i α C A

def correctionCost (k r : ℕ) (α C A : ℝ) :=
  ∑ t ∈ Icc 1 4, ∑ i ∈ Icc 2 (10-2*t), termCost k r i α C A

def classicalCost (k r : ℕ) (α C A γ J : ℝ) :=
  termCost k r 2 γ C (3 * Real.exp γ * J) + higherCost k r α C A

variable [NeZero r]
include q s p

theorem higher_decay :
    P.Decays w r α (higherCost k r α C A)
      (fun V u => higher H (P.fields w V (P.bundle u))) := by
  apply Decays.sum (Icc 3 10) (D := fun i => termCost k r i α C A)
    (U := fun i V u => term (H 0 i) (P.fields w V (P.bundle u)))
  intro i hi
  obtain ⟨x,y⟩ := mem_Icc.mp hi
  have b := s 0 i (by unfold Local.Listed; omega) (by simp; omega)
  exact P.term_decay q b p (tensor_nonneg b)

theorem correction_decay (hz : |z| ≤ 1) :
    P.Decays w r α (correctionCost k r α C A)
      (fun V u => corrections H z (P.fields w V (P.bundle u))) := by
  apply Decays.sum (Icc 1 4) (D := fun t => ∑ i ∈ Icc 2 (10-2*t), termCost k r i α C A)
    (U := fun t V u => z^(t-1) * ∑ i ∈ Icc 2 (10-2*t), term (H t i) (P.fields w V (P.bundle u)))
  intro t ht
  obtain ⟨x,y⟩ := mem_Icc.mp ht
  have b := Decays.sum (P := P) (w := w) (r := r) (α := α) (Icc 2 (10-2*t))
    (D := fun i => termCost k r i α C A)
    (U := fun i V u => term (H t i) (P.fields w V (P.bundle u))) (by
      intro i hi
      obtain ⟨e,f⟩ := mem_Icc.mp hi
      have h := s t i (by unfold Local.Listed; omega) (by simp; omega)
      exact P.term_decay q h p (tensor_nonneg h))
  refine (b.scale (z^(t-1))).mono le_rfl (mul_le_of_le_one_left b.nonneg ?_)
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hz

include a lγ in
theorem classical_decay (hσ : |σ| ≤ 1) :
    P.Decays w r (min α γ) (classicalCost k r α C A γ J) (P.classical w D H σ) := by
  have t := tensor_bound a lγ
  have y := P.higher_decay s p q
  have e : P.classical w D H σ = fun V u => term (tensor D) (P.fields w V (P.bundle u)) +
      σ * higher H (P.fields w V (P.bundle u)) := by
    funext V u
    rw [tensor_term a lγ]
    rfl
  rw [e]
  exact ((P.term_decay q t lγ (tensor_nonneg t)).mono (min_le_right _ _) le_rfl).add
    ((y.scale σ).mono (min_le_left _ _) (mul_le_of_le_one_left y.nonneg hσ))

end KSVacuum.Haar.Forest.Rect.Mesh
