import KSVacuum.RectInfluencePinned

/-!
# The output is an additional label in the marked norm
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

def withOutput (v : Vert n m l) (j : Fin r → Label n m l) (a : Fin (r+1)) : Vert n m l :=
  Fin.cases v (fun b => (j b).1.1) a

def widthWithOutput (v : Vert n m l) (j : Fin r → Label n m l) :=
  diameter (Grid.torus n m l) (withOutput v j)

omit [NeZero n] [NeZero m] [NeZero l] in
theorem width_le (v : Vert n m l) (j : Fin r → Label n m l) :
    widthWithOutput v j ≤ 2 * reachLabel v j := by
  let G := Grid.torus n m l
  have h (a) : G.dist v (withOutput v j a) ≤ reachLabel v j := by
    cases a using Fin.cases with
    | zero => simp [withOutput,Grid.self]
    | succ i => exact label_le v j i
  apply diameter_le
  intro a b
  rw [two_mul]
  refine (G.triangle _ v _).trans (add_le_add ?_ (h b))
  rw [G.sym]
  exact h a

omit [NeZero n] [NeZero m] [NeZero l] in
theorem width_observed (v : Vert n m l) (j : Fin r → Label n m l)
    (p : 0 < β) (d : 0 ≤ D) :
    exp (β*widthWithOutput v j) * majorant v D β j ≤ observedPrice v D β j := by
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ majorant v D β j by unfold majorant; positivity)
  apply exp_le_exp.mpr
  have u : (widthWithOutput v j : ℝ) ≤ 2 * reachLabel v j := by exact_mod_cast width_le v j
  linarith [mul_le_mul_of_nonneg_left u p.le]

end KSVacuum.Haar.Forest.Rect.Mesh
