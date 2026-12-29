import KSVacuum.VarianceRootLabelledCoordinates
import KSVacuum.VarianceSymmetryControlled

/-!
# The full flat decay rate in tree-chart Taylor extraction
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin entry
open Energy.Flow Perturbed.Variance.Roots
variable {n m l L d : ℕ} (v : Energy.Lattice)
variable [NeZero n] [NeZero m] [NeZero l]
  (F : Energy.Lattice → (Edge n m l → Color) → ℝ)
  (q : Slots d) {α B : ℝ}

def unpackParent (n m l : ℕ) [NeZero n] [NeZero m] [NeZero l] :
    (Edge n m l → Color) →L[ℝ] (Label n m l → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Edge n m l => Color) i.1)

theorem scalar_entry_link {f : (Edge n m l → Color) → ℝ}
    (h : ContDiffAt ℝ ∞ (f ∘ bundleParent n m l) 0) (j : Fin d → Label n m l) :
    entry (f ∘ bundleParent n m l) 0 j = linkEntry f j := by
  have s : ContDiffAt ℝ d f 0 := by
    have t : ContDiffAt ℝ d (f ∘ bundleParent n m l) (unpackParent n m l 0) := by
      rw [map_zero]
      exact contDiffAt_infty.mp h d
    exact t.comp 0 (unpackParent n m l).contDiff.contDiffAt
  rw [entry,Jets.compose_right (bundleParent n m l) (by rw [map_zero]; exact s),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero,linkEntry]
  simp only [bundleParent_axis,Function.comp_def]

theorem scalar_decay {f : (Edge n m l → Color) → ℝ} {x : Vert n m l}
    (h : Labelled (Grid.torus n m l) parentSite (2*α) d B 0 x ∅ (f ∘ bundleParent n m l))
    (hd : 0 < d) (j : Fin d → Label n m l) :
    |linkEntry f j| ≤ B * exp (-(2*α)*reachLabel x j) := by
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => labelDist x (j i))
  rw [← scalar_entry_link h.smooth,reachLabel,e]
  exact h.leg le_rfl j i

theorem flat_tree_weight (s : FitsWindow n m l L) (p : 0 < α) (hd : 0 < d)
    (h : Labelled (Grid.torus n m l) parentSite (2*α) d B 0 (project n m l v)
      ∅ (F v ∘ bundleParent n m l)) :
    weight α v q * |jetTensor (treePick n m l L) F d v q| ≤
      exp α * B * exp (-α*reachLabel (project n m l v) (slotLabels n m l q)) := by
  have b := h.price
  by_cases u : jetTensor (treePick n m l L) F d v q = 0
  · rw [u,abs_zero,mul_zero]
    positivity
  have t : |jetTensor (treePick n m l L) F d v q| ≤ |linkEntry (F v) (slotLabels n m l q)| := by
    rw [slot_impulse v F q u,abs_div,abs_of_nonneg (by positivity : 0 ≤ (d.factorial:ℝ))]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos d)
  have w := slot_weight v q s p.le (by linarith : α ≤ 2*(α/2)) (tensor_slots v L F d q u).2
  apply (mul_le_mul w (t.trans (scalar_decay h hd _)) (abs_nonneg _) (by positivity)).trans_eq
  rw [mul_mul_mul_comm,← exp_add]
  congr 2
  ring

end KSVacuum.Haar.Forest.Rect.Mesh
