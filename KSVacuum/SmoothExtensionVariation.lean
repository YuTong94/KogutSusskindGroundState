import KSVacuum.SmoothExtensionArray

/-!
# A uniform coordinate variation bound for the chosen smooth extension
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Radial

variable {I : Type} [Fintype I] {s : ℝ} (hs : 0 < s)
  (x y : Space I) (i : I) (a : Fin 3)
variable {W : Space I → ℝ} {B : ℝ}

def slope (s : ℝ) := if h : 0 < s then Classical.choose (clip_lipschitz h) else 0

theorem slope_nonneg (s : ℝ) : 0 ≤ slope s := by
  unfold slope
  split
  · exact (Classical.choose_spec (clip_lipschitz ‹_›)).1
  exact le_rfl

theorem triple_dist (x y : Triple) : dist x y ≤ sumDist x y := by
  rw [dist_eq_norm_sub]
  refine (pi_norm_le_iff_of_nonneg (sumDist_pos x y)).mpr fun i => ?_
  rw [Pi.sub_apply,← dist_eq_norm_sub]
  exact single_le_sum (f := fun i => dist (x i) (y i)) (fun _ _ => dist_nonneg) (mem_univ _)

theorem sum_triples :
    sumDist x y = ∑ i, sumDist (sector i x) (sector i y) := Fintype.sum_prod_type _

include hs

theorem clip_dist (x y : Triple) : dist (clip s x) (clip s y) ≤ slope s * dist x y := by
  rw [slope,dite_eq_left hs]
  exact (Classical.choose_spec (clip_lipschitz hs)).2 x y

theorem sum_truncate : sumDist (truncate s x) (truncate s y) ≤ 3*slope s * sumDist x y := by
  rw [sum_triples,sum_triples x y,mul_sum]
  apply sum_le_sum
  intro i _
  rw [sector_truncate,sector_truncate]
  refine (sumDist_bound ..).trans ?_
  rw [Fintype.card_fin,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((clip_dist hs _ _).trans
    (mul_le_mul_of_nonneg_left (triple_dist _ _) (slope_nonneg _))) (by norm_num)

theorem truncate_mem : truncate s x ∈ closedBall 0 (2*s) := by
  rw [mem_closedBall,dist_zero_right]
  exact truncate_bound hs x

theorem variation (h : Variation (closedBall 0 (2*s)) B W) :
    Variation Set.univ (B * (3*slope s)) (W ∘ truncate s) := by
  refine ⟨mul_nonneg h.pos (mul_nonneg (by norm_num) (slope_nonneg _)),?_⟩
  intro x _ y _
  rw [Function.comp_apply,Function.comp_apply,mul_assoc]
  exact (h.estimate _ (truncate_mem hs x) _ (truncate_mem hs y)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (sum_truncate hs x y) h.pos) _)

end KSVacuum.Perturbed.Radial
