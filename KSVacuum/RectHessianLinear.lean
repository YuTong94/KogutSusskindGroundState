import KSVacuum.RectHessianMarked

/-!
# Linear combinations and finite sums preserve the entrywise majorants
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  {F H : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
variable {P} (h : P.Decays w r α B F)
  (g : P.Decays w r α C H) (p : 0 < α)

include h

theorem Decays.mono (d : β ≤ α) (q : B ≤ C) : P.Decays w r β C F := by
  refine ⟨h.nonneg.trans q,h.smooth,?_,?_⟩
  · intro V u b hu j
    apply (h.bound b hu j).trans
    apply mul_le_mul q _ (Real.exp_pos _).le (h.nonneg.trans q)
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  intro V W u b b' hu j i L e
  apply (h.exterior b b' hu j i L e).trans
  apply mul_le_mul (mul_le_mul_of_nonneg_left q (by norm_num)) _
    (Real.exp_pos _).le (mul_nonneg (by norm_num) (h.nonneg.trans q))
  rw [Real.exp_le_exp]
  exact sub_le_sub (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (mul_le_mul_of_nonneg_right d (by positivity))

theorem Decays.scale (a : ℝ) :
    P.Decays w r α (|a| * B) (fun V y => a * F V y) := by
  have t {V u} (b : Curvature V w.parent) (hu : ‖u‖ ≤ w.core) (j : Fin r → P.Scalar) :
      entry (fun y => a * F V y) u j = a * entry (F V) u j := by
    change entry (a • F V) u j = _
    rw [entry,iteratedFDeriv_const_smul_apply (h.smooth b hu)]
    rfl
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,fun b hu =>
    contDiffAt_const.mul (h.smooth b hu),?_,?_⟩
  · intro V u b hu j
    rw [t b hu j,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound b hu j) (abs_nonneg _)
  intro V W u b b' hu j i L e
  rw [t b hu j,t b' hu j,← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (h.exterior b b' hu j i L e) (abs_nonneg a)).trans_eq ?_
  ring

include g in
theorem Decays.add : P.Decays w r α (B+C) (fun V y => F V y + H V y) := by
  have t {V u} (b : Curvature V w.parent) (hu : ‖u‖ ≤ w.core) (j : Fin r → P.Scalar) :
      entry (fun y => F V y + H V y) u j = entry (F V) u j + entry (H V) u j :=
    entry_add j (h.smooth b hu) (g.smooth b hu)
  refine ⟨add_nonneg h.nonneg g.nonneg,fun b hu => (h.smooth b hu).add (g.smooth b hu),?_,?_⟩
  · intro V u b hu j
    rw [t b hu j,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.bound b hu j) (g.bound b hu j))
  intro V W u b b' hu j i L e
  rw [t b hu j,t b' hu j,add_sub_add_comm,mul_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.exterior b b' hu j i L e)
    (g.exterior b b' hu j i L e))

omit h in
theorem Decays.sum {A : Type} {D : A → ℝ}
    {U : A → (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ} (S : Finset A)
    (d : ∀ i ∈ S, P.Decays w r α (D i) (U i)) :
    P.Decays w r α (∑ i ∈ S, D i) (fun V y => ∑ i ∈ S, U i V y) := by
  have t {V u} (b : Curvature V w.parent) (hu : ‖u‖ ≤ w.core) (j : Fin r → P.Scalar) :
      entry (fun y => ∑ i ∈ S, U i V y) u j = ∑ i ∈ S, entry (U i V) u j := by
    simpa only [← Finset.sum_apply] using
      entry_sum j S (F := fun i => U i V) (fun i hi => (d i hi).smooth b hu)
  refine ⟨sum_nonneg (fun i hi => (d i hi).nonneg),fun b hu =>
    ContDiffAt.sum (fun i hi => (d i hi).smooth b hu),?_,?_⟩
  · intro V u b hu j
    rw [t b hu j,sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i hi => (d i hi).bound b hu j))
  intro V W u b b' hu j i L e
  rw [t b hu j,t b' hu j,← sum_sub_distrib,mul_sum,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun a ha => (d a ha).exterior b b' hu j i L e))

end KSVacuum.Haar.Forest.Rect.Mesh
