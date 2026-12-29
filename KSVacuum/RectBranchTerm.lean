import KSVacuum.RectBranchTail

/-!
# Summing rooted joint derivatives with a distinguished free label
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates Jets Metric Finset
variable {k n m l r N M T : ℕ}
  {V W : Edge n m l → GroupQ} {X Y : Edge n m l → Color}
  (w : Window k) {ε δ : ℝ}
variable (P : Mesh k N M T n m l) (x : Vert N M T)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  {d : ℕ} {α C J R : ℝ} {A : Coefficient d}
  (q : Bounds w (r+1) C)
  {u : P.Scalar → ℝ} (b : Curvature V (w.parent/2)) (h : ‖u‖ ≤ w.core)
  (g : ‖X‖ ≤ w.parentRadius)
  (s : Controlled A α J) (p : 0 < α) (c : 0 ≤ J)
open ArrayChart
variable (i : P.Scalar)

include q b h g s p c

def jointTerm (A : Coefficient d) (V : Edge n m l → GroupQ) :=
  ∑ x : Vert N M T, P.jointRoot w A V x

omit q b h g s p c in
theorem jointTerm_apply (y : P.Joint) :
    P.jointTerm w A V y = term A (P.fields w (shiftedParent V y.1) (P.bundle y.2)) := by
  rw [jointTerm,Finset.sum_apply]
  rfl

theorem force_term : ForceCost r (P.jointTerm w A V) (X,u) (termCost k (r+1) d α C J) := by
  have t (x) (_ : x ∈ (univ : Finset (Vert N M T))) := P.joint_smooth w x q b h g s p c
  have pos : 0 ≤ rootCost k (r+1) d α C J := rootCost_nonneg c
  refine ⟨?_,mul_nonneg pos (mul_nonneg (by positivity)
    (Hessian.price_nonneg (by norm_num) (by positivity) _)),fun i => ?_⟩
  · simpa only [jointTerm,← Finset.sum_apply] using ContDiffAt.sum t
  rw [jointTerm,tagged_sum i univ t]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ =>
    P.tagged_root w x q b h g s p c i)).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (P.root_sum p i) pos

end KSVacuum.Haar.Forest.Rect.Mesh
