import KSVacuum.RectInfluenceApplication

/-!
# Distance from any retained label to the set of changed parent links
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
variable {β D : ℝ} {Z : Finset (Vert n m l)} (z : Z.Nonempty)
  {W : Edge n m l → GroupQ} (u : Outside Z V W)
  {H : (Edge n m l → Color) → ℝ} (j : Fin r → Label n m l) (b : Fin (r+1))

def distanceTo (Z : Finset (Vert n m l)) (z : Z.Nonempty) (v : Vert n m l) :=
  Z.inf' z ((Grid.torus n m l).dist v)

omit [NeZero n] [NeZero m] [NeZero l] in
theorem distance_label : distanceTo Z z (withOutput v j b) ≤
    distanceTo Z z v + reachLabel v j := by
  let G := Grid.torus n m l
  obtain ⟨i,hi,e⟩ := exists_mem_eq_inf' z (G.dist v)
  have l : distanceTo Z z v = G.dist v i := e
  have t : G.dist v (withOutput v j b) ≤ reachLabel v j := by
    cases b using Fin.cases with
    | zero => simp [withOutput,Grid.self]
    | succ a => exact label_le v j a
  rw [l,add_comm]
  refine (inf'_le _ hi).trans ((G.triangle _ v _).trans (add_le_add ?_ le_rfl))
  rw [G.sym]
  exact t

include u in
theorem outside_agree (l : S < distanceTo Z z v) : Agree v S V W := by
  intro i hi
  apply u
  intro h
  exact (not_lt.mpr ((torus_iff _ _).mpr hi)) (l.trans_le (inf'_le _ h))

theorem difference_entry (F H : (Edge n m l → Color) → ℝ) :
    |linkEntry F j - linkEntry H j| ≤
    ‖iteratedFDeriv ℝ r F 0 - iteratedFDeriv ℝ r H 0‖ := by
  rw [← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ r F 0 - iteratedFDeriv ℝ r H 0).le_opNorm (impulse ∘ j)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun a _ => impulse_norm (j a))))

end KSVacuum.Haar.Forest.Rect.Mesh
