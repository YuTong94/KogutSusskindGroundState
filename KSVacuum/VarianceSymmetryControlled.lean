import KSVacuum.VarianceSymmetryWeight

/-!
# Uniform summation of the finite tree jets from an exterior influence bound
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l L d : ℕ} (v : Energy.Lattice)

variable [NeZero n] [NeZero m] [NeZero l]
  (F : Energy.Lattice → (Edge n m l → Color) → ℝ)
  (q : Slots d) {α β C R : ℝ} {K : ℕ → ℝ}


def treePrice (R α C : ℝ) (K : ℕ → ℝ) (β : ℝ) (d : ℕ) :=
  exp β * (componentPrice C R α K d * reachPrice (influenceExponent α d) d)

/-- The support is finite, but the bound is independent of both the box and
the torus. The unit offset in the radius accounts for the outgoing endpoint. -/
theorem treeJet_controlled (p : FitsWindow n m l L)
    (h : ∀ v, Influence (project n m l v) R α C K (F v))
    (hd : 0 < d) (b : 0 ≤ β) (a : β ≤ 2*influenceExponent α d) :
    Controlled (jetTensor (treePick n m l L) F d) β (treePrice R α C K β d) := by
  intro v
  refine ⟨treeJet_summable v L F d β,?_⟩
  let O := observedPrice (r := d) (project n m l v) (componentPrice C R α K d)
    (influenceExponent α d)
  have u : 0 < influenceExponent α d := by
    have := (h v).rate
    unfold influenceExponent
    positivity
  have o : ∀ j, 0 ≤ O j := observed_nonneg _ ((h v).price_nonneg d) _
  calc
    _ = ∑ q ∈ slotLists v L d, weight β v q * |jetTensor (treePick n m l L) F d v q| := by
      apply tsum_eq_sum
      intro q hq
      have z : jetTensor (treePick n m l L) F d v q = 0 :=
        Classical.byContradiction fun y => hq (tensor_slots v L F d q y).1
      rw [z,abs_zero,mul_zero]
    _ ≤ ∑ q ∈ slotLists v L d, exp β * O (slotLabels n m l q) :=
      sum_le_sum fun q _ => tree_weighted v F q p (h v) hd b a
    _ = exp β * ∑ j ∈ (slotLists v L d).image (slotLabels n m l), O j := by
      rw [sum_image (slotLabels_injective v p),mul_sum]
    _ ≤ exp β * ∑ j, O j := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => o _)) (exp_pos _).le
    _ ≤ treePrice R α C K β d := mul_le_mul_of_nonneg_left
      (output_sum _ u ((h v).price_nonneg d) hd) (exp_pos _).le

variable {G : Coefficient d}

theorem controlled_scale (h : Controlled G β C) (s : ℝ) :
    Controlled (fun v q => s * G v q) β (|s| * C) := by
  intro v
  have e : (fun q => weight β v q * |s * G v q|) =
      (fun q => |s| * (weight β v q * |G v q|)) := by
    funext q
    rw [abs_mul,mul_left_comm]
  rw [e]
  refine ⟨(h v).1.mul_left _,?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (h v).2 (abs_nonneg _)

theorem controlled_increase {D : ℝ} (h : Controlled G β C) (u : C ≤ D) :
    Controlled G β D :=
  fun v => ⟨(h v).1,(h v).2.trans u⟩

end KSVacuum.Haar.Forest.Rect.Mesh
