import KSVacuum.RectVariationUniform

/-!
# Finite linear operations on parent-variation majorants
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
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
variable {P} (h : P.Stable w r α B F)
  (g : P.Stable w r α C H) (p : 0 < α)

include h

theorem Stable.mono (d : β ≤ α) (q : B ≤ C) : P.Stable w r β C F := by
  refine ⟨h.nonneg.trans q,h.smooth,?_⟩
  intro V u X Y b hu a₁ a₂ j
  apply (h.change b hu a₁ a₂ j).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul q _ (Real.exp_pos _).le (h.nonneg.trans q)
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem Stable.scale (a : ℝ) :
    P.Stable w r α (|a| * B) (fun V y => a * F V y) := by
  have t {V u} (b : Curvature V w.parent) (hu : ‖u‖ ≤ w.core) (j : Fin r → P.Scalar) :
      entry (fun y => a * F V y) u j = a * entry (F V) u j := by
    change entry (a • F V) u j = _
    rw [entry,iteratedFDeriv_const_smul_apply (h.smooth b hu)]
    rfl
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,fun b hu =>
    contDiffAt_const.mul (h.smooth b hu),?_⟩
  intro V u X Y b hu a₁ a₂ j
  rw [t (shifted_ok w b a₁) hu j,t (shifted_ok w b a₂) hu j,← mul_sub,abs_mul]
  refine (mul_le_mul_of_nonneg_left (h.change b hu a₁ a₂ j) (abs_nonneg a)).trans_eq ?_
  ring

include g in
theorem Stable.add : P.Stable w r α (B+C) (fun V y => F V y + H V y) := by
  have t {V u} (b : Curvature V w.parent) (hu : ‖u‖ ≤ w.core) (j : Fin r → P.Scalar) :
      entry (fun y => F V y + H V y) u j = entry (F V) u j + entry (H V) u j :=
    entry_add j (h.smooth b hu) (g.smooth b hu)
  refine ⟨add_nonneg h.nonneg g.nonneg,fun b hu => (h.smooth b hu).add (g.smooth b hu),?_⟩
  intro V u X Y b hu a₁ a₂ j
  rw [t (shifted_ok w b a₁) hu j,t (shifted_ok w b a₂) hu j,add_sub_add_comm,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.change b hu a₁ a₂ j)
    (g.change b hu a₁ a₂ j))

omit h in
theorem Stable.sum {A : Type} {D : A → ℝ}
    {U : A → (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ} (S : Finset A)
    (d : ∀ i ∈ S, P.Stable w r α (D i) (U i)) :
    P.Stable w r α (∑ i ∈ S, D i) (fun V y => ∑ i ∈ S, U i V y) := by
  have t {V u} (b : Curvature V w.parent) (hu : ‖u‖ ≤ w.core) (j : Fin r → P.Scalar) :
      entry (fun y => ∑ i ∈ S, U i V y) u j = ∑ i ∈ S, entry (U i V) u j := by
    simpa only [← Finset.sum_apply] using
      entry_sum j S (F := fun i => U i V) (fun i hi => (d i hi).smooth b hu)
  refine ⟨sum_nonneg (fun i hi => (d i hi).nonneg),fun b hu =>
    ContDiffAt.sum (fun i hi => (d i hi).smooth b hu),?_⟩
  intro V u X Y b hu a₁ a₂ j
  rw [t (shifted_ok w b a₁) hu j,t (shifted_ok w b a₂) hu j,← sum_sub_distrib,sum_mul,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun a ha => (d a ha).change b hu a₁ a₂ j))

end KSVacuum.Haar.Forest.Rect.Mesh
