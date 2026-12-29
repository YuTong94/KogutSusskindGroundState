import KSVacuum.VarianceSymmetryLimit
import KSVacuum.RectVariationScale
import KSVacuum.RectTensorSplit

/-!
# Continuity of a rooted action term under uniformly summable coefficient limits
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {I : Type} {u : Filter I} {j d : ℕ} {α C : ℝ}
  {F : I → Coefficient d} {H : Coefficient d} {G : I → Entries} {A : Entries}

variable {n m l : ℕ} (v : Energy.Lattice) (V : Edge n m l → GroupQ)


theorem slotList_of_reach (q : Slots d) {L : ℕ} (h : reach v q ≤ L) : q ∈ slotLists v L d := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have a : Series.distance v (q i).1 ≤ reach v q :=
    Finset.le_sup (f := fun i => Series.distance v (q i).1) (mem_univ i)
  exact mem_product.mpr ⟨slot_of_distance v L _ (a.trans h),mem_univ _⟩

theorem near_evaluate (H : Coefficient d) (L : ℕ) :
    evaluate (nearPart H L) v V =
      ∑ q ∈ slotLists v L d, Series.contribution (nearPart H L) v V q := by
  apply tsum_eq_sum
  intro q h
  have b : ¬reach v q < L := fun t => h (slotList_of_reach v q t.le)
  rw [Series.contribution,nearPart,ite_eq_right b,zero_mul]

theorem near_limit (h : ∀ v q, Tendsto (fun i => F i v q) u (𝓝 (H v q))) (L : ℕ) :
    Tendsto (fun i => evaluate (nearPart (F i) L) v V) u (𝓝 (evaluate (nearPart H L) v V)) := by
  simp only [near_evaluate]
  apply tendsto_finsetSum
  intro q _
  by_cases b : reach v q < L
  · simp only [Series.contribution,nearPart,ite_eq_left b]
    exact (h v q).mul_const _
  simp only [Series.contribution,nearPart,ite_eq_right b,zero_mul]
  exact tendsto_const_nhds

variable [u.NeBot]

theorem evaluate_limit (p : 0 < α) (a : ∀ᶠ i in u, Controlled (F i) α C)
    (h : ∀ v q, Tendsto (fun i => F i v q) u (𝓝 (H v q))) :
    Tendsto (fun i => evaluate (F i) v V) u (𝓝 (evaluate H v V)) := by
  have b := controlled_limit a h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨L,hL⟩ := buffer_exists (half_pos p) hε (Series.cost (α/2) d * 2^d * C)
  filter_upwards [a,Metric.tendsto_nhds.mp (near_limit v V h L) _ (half_pos hε)] with i ai z
  rw [Real.dist_eq] at z
  rw [Real.dist_eq,ai.split v p L V,b.split v p L V,add_sub_add_comm]
  have t : |evaluate (farPart (F i) L) v V - evaluate (farPart H L) v V| ≤ ε/2 := by
    refine (abs_sub _ _).trans ((add_le_add
      ((ai.far p L).estimate v (half_pos p) (full_curvature V))
      ((b.far p L).estimate v (half_pos p) (full_curvature V))).trans ?_)
    exact le_trans (le_of_eq (by ring)) hL
  exact (abs_add_le _ _).trans_lt (by linarith only [t,z])

end KSVacuum.Haar.Forest.Rect.Mesh
