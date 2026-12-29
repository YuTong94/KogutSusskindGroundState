import KSVacuum.VarianceRootLabelledFold

/-!
# Mixed coordinate chain rules with arbitrary input and output index sets
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}
variable {w : I → ℝ} {K : ℝ} (p : 0 < β) (l : β < α)
variable [Fintype I] [Fintype J] {ρ : J → I}
variable {F : (A → ℝ) → J → ℝ} {φ : (J → ℝ) → ℝ}
  (a : Packed G ρ V D s) (v : 0 ≤ C)

omit [Fintype A] in
theorem grad_composite_at (h : DifferentiableAt ℝ φ (F x)) (e : DifferentiableAt ℝ F x)
    (j : A) : grad j (φ ∘ F) x = ∑ i, grad i φ (F x) * grad j (fun y => F y i) x := by
  rw [grad,(h.hasFDerivAt.comp x e.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,
    ← linear_sum]
  refine sum_congr rfl fun i _ => ?_
  have z : fderiv ℝ (fun y => F y i) x =
      (ContinuousLinearMap.proj i).comp (fderiv ℝ F x) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) i).hasFDerivAt.comp x
      e.hasFDerivAt).fderiv
  rw [grad,grad,z]
  rfl

theorem grad_composite (h : ContDiffAt ℝ ∞ φ (F x)) (e : ContDiffAt ℝ ∞ F x) (j : A) :
    grad j (φ ∘ F) =ᶠ[𝓝 x] fun y => ∑ i, grad i φ (F y) * grad j (fun z => F z i) y := by
  have l : (1:WithTop ℕ∞) ≤ ∞ := by simp
  filter_upwards [e.continuousAt.eventually ((h.of_le l).eventually (by simp)),
    (e.of_le l).eventually (by simp)] with y u w
  exact grad_composite_at (u.differentiableAt (by simp)) (w.differentiableAt (by simp)) j

def Positioned (G : Hessian.Grid I) (c : A → I) (ρ : J → I) (α : ℝ) (n : ℕ) (B : ℝ)
    (x : A → ℝ) (F : (A → ℝ) → J → ℝ) :=
  ∀ i, Labelled G c α n B x (ρ i) ∅ (fun y => F y i)

namespace Positioned
variable (u : Positioned G c ρ α n B x F)
include u

omit [Fintype I] in
theorem smooth : ContDiffAt ℝ ∞ F x := contDiffAt_pi.mpr fun i => (u i).smooth

omit [Fintype I] [Fintype J] in
theorem weaken (p : β ≤ α) (q : r ≤ n) (y : B ≤ C) : Positioned G c ρ β r C x F :=
  fun i => (u i).weaken p q y Set.Subset.rfl

omit [Fintype I] [Fintype J] in
theorem reduce (p : β ≤ α) : Positioned G c ρ β n B x F := fun i => (u i).reduce p

omit [Fintype I] [Fintype J] in
theorem shrink (q : r ≤ n) : Positioned G c ρ α r B x F := fun i => (u i).shrink q

omit [Fintype I] [Fintype J] in
theorem enlarge (y : B ≤ C) : Positioned G c ρ α n C x F := fun i => (u i).enlarge y

end Positioned

def chainPrice (V D δ B C : ℝ) (s : ℕ) : ℕ → ℝ
  | 0 => B
  | n+1 => max B (linkPrice V D (δ/2) (chainPrice V D (δ/2) B C s n) C s n)
termination_by n => n

theorem chain_floor (V D δ B C : ℝ) (s n : ℕ) : B ≤ chainPrice V D δ B C s n := by
  cases n with
  | zero => rw [chainPrice]
  | succ n => rw [chainPrice]; exact le_max_left ..

omit [Fintype I] in
theorem Labelled.pre_mark (h : Labelled G ρ α n B (F x) i M φ) (e : ContDiffAt ℝ ∞ F x) :
    Labelled G c α 0 B x i M (φ ∘ F) :=
  initial (h.smooth.comp x e) h.value (fun _ hj => (h.pin hj).value)

end KSVacuum.Perturbed.Variance.Roots
