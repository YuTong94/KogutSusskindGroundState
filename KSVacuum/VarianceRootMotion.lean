import KSVacuum.VarianceRootDistance

/-!
# Exponentially small changes in the action of a matrix at one output
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} {G : Hessian.Grid I} {i j k a : I}
  {α β γ η B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : I → ℝ} {f g : (I → ℝ) → ℝ}
  {H K P Q : Mat I}
  (p : 0 < α) (q : 0 < β) (l : α ≤ β)
variable [Fintype I] (geo : G.Growth V d) (v : 0 ≤ V)


include p in
theorem propagate (h : G.Rows α M H) (b : 0 ≤ B)
    (u : ∀ i, |x i| ≤ B * depthWeight G α a S i) (i : I) :
    |(H *ᵥ x) i| ≤ M * B * depthWeight G α a S i := by
  have t : 0 ≤ depthWeight G α a S i := depth_pos.le
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h i) (mul_nonneg b t))
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((u j).trans
    (mul_le_mul_of_nonneg_left (depth_move p a S i j) b)) (abs_nonneg _)).trans_eq (by ring)

structure RowMotion (G : Hessian.Grid I) (α : ℝ) (a : I) (S : ℕ) (B : ℝ) (H K : Mat I) : Prop where
  nonneg : 0 ≤ B
  bound : ∀ x i, |(H *ᵥ x) i - (K *ᵥ x) i| ≤ B * ‖x‖ * depthWeight G α a S i

namespace RowMotion
variable (h : RowMotion G α a S B H K) (w : RowMotion G α a S C P Q)

theorem unchanged (H : Mat I) : RowMotion G α a S 0 H H :=
  ⟨le_rfl,fun x i => by simp⟩

include h

theorem weaken (u : β ≤ α) (l : B ≤ C) : RowMotion G β a S C H K :=
  ⟨h.nonneg.trans l,fun x i => (h.bound x i).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right l (norm_nonneg _))
      (depth_mono u a S i) depth_pos.le (mul_nonneg (h.nonneg.trans l) (norm_nonneg _)))⟩

theorem symm : RowMotion G α a S B K H :=
  ⟨h.nonneg,fun x i => by rw [abs_sub_comm]; exact h.bound x i⟩

theorem entry (i j : I) : |H i j - K i j| ≤ B * depthWeight G α a S i := by
  have e := h.bound (axis j) i
  have y (M : Mat I) : (M *ᵥ axis j) i = M i j := by simp [mulVec,dotProduct,axis_at]
  rw [y,y] at e
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right h.nonneg (axis_norm _)) depth_pos.le)

theorem trans (e : RowMotion G α a S C K P) : RowMotion G α a S (B+C) H P := by
  refine ⟨add_nonneg h.nonneg e.nonneg,fun x i => ?_⟩
  rw [add_mul,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (h.bound x i) (e.bound x i))

include w in
theorem add : RowMotion G α a S (B+C) (H+P) (K+Q) := by
  refine ⟨add_nonneg h.nonneg w.nonneg,fun x i => ?_⟩
  rw [add_mulVec,add_mulVec,Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.bound x i) (w.bound x i))

include w in
theorem sub : RowMotion G α a S (B+C) (H-P) (K-Q) := by
  refine ⟨add_nonneg h.nonneg w.nonneg,fun x i => ?_⟩
  rw [sub_mulVec,sub_mulVec,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h.bound x i) (w.bound x i))

theorem scale {t : ℝ} (u : |t| ≤ C) : RowMotion G α a S (C*B) (t • H) (t • K) := by
  have c := (abs_nonneg _).trans u
  refine ⟨mul_nonneg c h.nonneg,fun x i => ?_⟩
  rw [smul_mulVec,smul_mulVec,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_sub,abs_mul,mul_assoc C,mul_assoc C]
  exact mul_le_mul u (h.bound x i) (abs_nonneg _) c

include p in
theorem left (u : G.Bound β M P) (d : α ≤ β) (m : 0 ≤ M) :
    RowMotion G α a S (M*B) (P*H) (P*K) := by
  refine ⟨mul_nonneg m h.nonneg,fun x i => ?_⟩
  rw [← mulVec_mulVec,← mulVec_mulVec,← Pi.sub_apply,← mulVec_sub,mul_assoc M]
  exact propagate p (u.lower d).1 (mul_nonneg h.nonneg (norm_nonneg _)) (h.bound x) i

include q in
theorem right (u : G.Bound β M P) (m : 0 ≤ M) :
    RowMotion G α a S (B*M) (H*P) (K*P) := by
  refine ⟨mul_nonneg h.nonneg m,fun x i => ?_⟩
  rw [← mulVec_mulVec,← mulVec_mulVec,mul_assoc B]
  exact (h.bound _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (u.1.norm q.le m x) h.nonneg) depth_pos.le)

end RowMotion

end KSVacuum.Perturbed.Variance.Roots
