import KSVacuum.RectInfluenceStationary

/-!
# Period-independent sums for arbitrary input labels including repeated links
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

def reachLabel (v : Vert n m l) (j : Fin r → Label n m l) :=
  univ.sup fun i => labelDist v (j i)

omit [NeZero n] [NeZero m] [NeZero l] in
theorem label_le (v : Vert n m l) (j : Fin r → Label n m l) (i : Fin r) :
    labelDist v (j i) ≤ reachLabel v j := le_sup (f := fun a => labelDist v (j a)) (mem_univ i)

theorem label_sum (v : Vert n m l) (p : 0 < α) :
    ∑ b : Label n m l, exp (-α * labelDist v b) ≤ 9 * price 8 (2*α) 3 := by
  have t := (Grid.torus_volume n m l).growth.shell (by norm_num) (show 0 < 2*α by positivity) v
  rw [mul_div_cancel_left₀ _ two_ne_zero] at t
  rw [Fintype.sum_prod_type]
  simp only [labelDist,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
  unfold Grid.d at t
  linarith

def reachPrice (α : ℝ) (r : ℕ) := (9 * price 8 (2*(α/r)) 3)^r

theorem reach_sum (v : Vert n m l) (p : 0 < α) (hr : 0 < r) :
    ∑ j : Fin r → Label n m l, exp (-α * reachLabel v j) ≤ reachPrice α r := by
  have r₀ : 0 < (r:ℝ) := by exact_mod_cast hr
  let f := fun (_ : Fin r) (b : Label n m l) => exp (-(α/r) * labelDist v b)
  calc
    _ ≤ ∑ j : Fin r → Label n m l, ∏ i, f i (j i) := by
      refine sum_le_sum fun j _ => ?_
      unfold f
      rw [← exp_sum,exp_le_exp]
      have a : -α * reachLabel v j = ∑ _ : Fin r, -(α/r) * reachLabel v j := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
      rw [a]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (label_le _ _ _))
        (neg_nonpos.mpr (by positivity))
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum (κ := fun _ : Fin r => Label n m l) f).symm
    _ ≤ _ := by
      simp only [f,prod_const,card_univ,Fintype.card_fin]
      exact pow_le_pow_left₀ (by positivity) (label_sum v (by positivity)) _

end KSVacuum.Haar.Forest.Rect.Mesh
