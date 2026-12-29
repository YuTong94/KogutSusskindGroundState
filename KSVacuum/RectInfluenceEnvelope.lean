import KSVacuum.RectInfluenceSum

/-!
# A common exponential majorant for derivatives of a rooted output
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

def majorant (v : Vert n m l) (D β : ℝ) (j : Fin r → Label n m l) :=
  D * exp (-(4*β)*reachLabel v j)

def observedPrice (v : Vert n m l) (D β : ℝ) (j : Fin r → Label n m l) :=
  exp (2*β*reachLabel v j) * majorant v D β j

def influenceExponent (α : ℝ) (r : ℕ) := α/2^r/4

theorem Influence.dominates (h : Influence v R α C K F) (hr : 0 < r)
    (j : Fin r → Label n m l) :
    |linkEntry F j| ≤ majorant v (componentPrice C R α K r) (influenceExponent α r) j := by
  obtain ⟨a,_,e⟩ := exists_mem_eq_sup univ (show (univ : Finset (Fin r)).Nonempty from
    ⟨⟨0,hr⟩,mem_univ _⟩) (fun i => labelDist v (j i))
  have u : reachLabel v j = labelDist v (j a) := e
  rw [majorant,u,influenceExponent,mul_div_cancel₀ _ (show (4:ℝ) ≠ 0 by norm_num)]
  exact h.entry j a

omit [NeZero n] [NeZero m] [NeZero l] in
theorem observed_eq (v : Vert n m l) (D β : ℝ) (j : Fin r → Label n m l) :
    observedPrice v D β j =
      D * exp (-β*reachLabel v j) * exp (-β*reachLabel v j) := by
  rw [observedPrice,majorant,mul_left_comm,← exp_add,mul_assoc D,← exp_add]
  congr 2
  ring

theorem output_sum (v : Vert n m l) (p : 0 < β) (d : 0 ≤ D) (hr : 0 < r) :
    ∑ j : Fin r → Label n m l, observedPrice v D β j ≤ D * reachPrice β r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reach_sum v p hr) d)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [observed_eq]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.le) (by positivity)))

end KSVacuum.Haar.Forest.Rect.Mesh
