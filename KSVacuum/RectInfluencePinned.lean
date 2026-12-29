import KSVacuum.RectInfluenceEnvelope

/-!
# Uniform summation with any prescribed input link or prescribed output
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Hessian Hessian.Coordinates Finset Real
variable {k n m l r N M T S : ℕ}
  {v : Vert n m l} {V : Edge n m l → GroupQ}
  {X : Edge n m l → Color}
  [NeZero n] [NeZero m] [NeZero l]
  {R α C : ℝ} {K : ℕ → ℝ} {F : (Edge n m l → Color) → ℝ}
variable {β D : ℝ} {P : Mesh k N M T n m l}

theorem reachPrice_nonneg (p : 0 < β) (hr : 0 < r) : 0 ≤ reachPrice β r :=
  pow_nonneg (mul_nonneg (by norm_num) (price_nonneg (by norm_num) (by positivity) _)) _

theorem label_pinned (v : Vert n m l) (p : 0 < β) (d : 0 ≤ D)
    (a : Fin r) (b : Label n m l) :
    ∑ j ∈ pins a b, observedPrice v D β j ≤ D * reachPrice β r * exp (-β*labelDist v b) := by
  have hr : 0 < r := (Nat.zero_le a.val).trans_lt a.isLt
  have e : 0 ≤ D * exp (-β*labelDist v b) := by positivity
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reach_sum v p hr) e)
  rw [mul_sum]
  have u : pins a b ⊆ (univ : Finset (Fin r → Label n m l)) := subset_univ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg u (fun _ _ _ => by positivity))
  refine sum_le_sum fun j hj => ?_
  have y : j a = b := by simpa only [pins,mem_filter,mem_univ,true_and] using hj
  rw [observed_eq,← y]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (label_le _ _ _))
      (neg_nonpos.mpr p.le))) d) (exp_pos _).le

variable [NeZero N] [NeZero M] [NeZero T]

theorem input_sum (P : Mesh k N M T n m l) (p : 0 < β) (d : 0 ≤ D)
    (a : Fin r) (b : Label n m l) :
    ∑ i, ∑ j ∈ pins a b, observedPrice (P.location i) D β j ≤
      D * reachPrice β r * price (multiplicity k*8) (2*β) 3 := by
  obtain ⟨x,hx⟩ := P.location_surjective b.1.1
  have e := (P.volume 0).2.shell (by positivity) (show 0 < 2*β by positivity) x
  rw [mul_div_cancel_left₀ _ two_ne_zero] at e
  have hr : 0 < r := (Nat.zero_le a.val).trans_lt a.isLt
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (mul_nonneg d (reachPrice_nonneg p hr)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Grid.flip]
  have g : P.scalarGrid.d i x = (labelDist (P.location i) b : ℝ) := by
    rw [Grid.d,labelDist,← hx]
    rfl
  rw [g]
  exact label_pinned _ p d a b

end KSVacuum.Haar.Forest.Rect.Mesh
