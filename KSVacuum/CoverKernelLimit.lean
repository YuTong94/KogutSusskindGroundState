import KSVacuum.CoverKernelTransfer
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Passing uniformly weighted bounds through pointwise limits on the cover
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Filter Topology
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {F : ℕ → X → X → ℝ}

theorem Mass.of_partials {f : X → ℝ} (u : ∀ x, 0 ≤ f x) (v : ∀ s : Finset X, ∑ x ∈ s, f x ≤ C) :
    Mass f C :=
  ⟨u,summable_of_sum_le u v,Real.tsum_le_of_sum_le u v⟩

theorem Rows.limit (h : ∀ n, Rows G α C (F n))
    (l : ∀ x y, Tendsto (fun n => F n x y) atTop (𝓝 (A x y))) :
    Rows G α C A := by
  refine ⟨(h 0).rate,(h 0).pos,fun x => Mass.of_partials
    (fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _)) ?_⟩
  intro s
  have t (y : X) : Tendsto (fun n => charged G α (F n) x y) atTop (𝓝 (charged G α A x y)) :=
    tendsto_const_nhds.mul (l x y).abs
  apply le_of_tendsto (tendsto_finsetSum s (fun y _ => t y))
  exact Eventually.of_forall fun n =>
    (((h n).total x).summable.sum_le_tsum s (fun _ _ => ((h n).total x).nonneg _)).trans
      ((h n).total x).bound

theorem Rows.extract [Countable X] {H : Finset X → X → X → ℝ}
    (p : ∀ s, Rows G α C (H s)) :
    ∃ (A : X → X → ℝ) (S : ℕ → Finset X), Tendsto S atTop atTop ∧
      (∀ x y, Tendsto (fun n => H (S n) x y) atTop (𝓝 (A x y))) ∧ Rows G α C A := by
  obtain ⟨s,v⟩ := exists_seq_tendsto (atTop : Filter (Finset X))
  let T (n : ℕ) (z : X × X) := H (s n) z.1 z.2
  have k : IsCompact {t : X × X → ℝ | ∀ z, t z ∈ Metric.closedBall 0 C} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  obtain ⟨L,_,σ,m,d⟩ := k.tendsto_subseq (x := T) (fun n z => by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    exact (p (s n)).absolute z.1 z.2)
  have l (x y : X) : Tendsto (fun n => H (s (σ n)) x y) atTop (𝓝 (L (x,y))) :=
    tendsto_pi_nhds.mp d (x,y)
  exact ⟨fun x y => L (x,y),s ∘ σ,v.comp m.tendsto_atTop,l,
    Rows.limit (F := fun n => H (s (σ n))) (fun n => p _) l⟩

theorem Rows.comp_limit (a : Rows G α C A) (p : ∀ n, Rows G α D (F n))
    (l : ∀ x y, Tendsto (fun n => F n x y) atTop (𝓝 (B x y))) (x z : X) :
    Tendsto (fun n => comp A (F n) x z) atTop (𝓝 (comp A B x z)) := by
  refine tendsto_tsum_of_dominated_convergence (f := fun n y => A x y * F n y z)
    ((a.plain x).summable.mul_right D) (fun y => tendsto_const_nhds.mul (l y z)) ?_
  refine Eventually.of_forall fun n y => ?_
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left ((p n).absolute y z) (abs_nonneg _)

theorem Rows.limit_comp (a : Rows G α C (fun x y => A y x)) (p : ∀ n, Rows G α D (F n))
    (l : ∀ x y, Tendsto (fun n => F n x y) atTop (𝓝 (B x y))) (x z : X) :
    Tendsto (fun n => comp (F n) A x z) atTop (𝓝 (comp B A x z)) := by
  refine tendsto_tsum_of_dominated_convergence (f := fun n y => F n x y * A y z)
    ((a.plain z).summable.mul_left D) (fun y => (l x y).mul tendsto_const_nhds) ?_
  refine Eventually.of_forall fun n y => ?_
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right ((p n).absolute x y) (abs_nonneg _)

end KSVacuum.Hessian.Cover
