import KSVacuum.VarianceRootLabelledGraph

/-!
# Spatially anchored derivative formula for an implicit graph
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {I A J : Type} [Fintype A]
  {G : Hessian.Grid I} {c : A → I} {i j k : I} {M N T : Set I} {x : A → ℝ}
  {α β γ B C D V L : ℝ} {s n r : ℕ} {f g : (A → ℝ) → ℝ}
variable {ρ : J → I} {H K : (A → ℝ) → Mat J}
variable {F Y : (A → ℝ) → J → ℝ}
open Matrix
variable [Fintype J] {Q : ((J ⊕ A) → ℝ) → J → ℝ}

def vectorPartial (k : A) (F : (A → ℝ) → J → ℝ) (x : A → ℝ) :=
  fun i => grad k (fun y => F y i) x

theorem equation_partial (h : ContDiffAt ℝ ∞ Q (graphField F x)) (e : ContDiffAt ℝ ∞ F x)
    (w : Q ∘ graphField F =ᶠ[𝓝 x] fun _ => 0) (k : A) :
    ∀ᶠ y in 𝓝 x, jacobianOn Sum.inl Q (graphField F y) *ᵥ vectorPartial k F y =
      - vectorPartial (.inr k) Q (graphField F y) := by
  have u (i : J) : (fun z => Q z i) ∘ graphField F =ᶠ[𝓝 x] fun _ => 0 :=
    w.mono fun _ hz => congrFun hz i
  have z (i : J) : ∀ᶠ y in 𝓝 x,
      (jacobianOn Sum.inl Q (graphField F y) *ᵥ vectorPartial k F y) i =
      - vectorPartial (.inr k) Q (graphField F y) i := by
    filter_upwards [graphField_chain (φ := fun z => Q z i) (contDiffAt_pi.mp h i) e k,
      (u i).fderiv (𝕜 := ℝ)] with y hy b
    have t : grad k ((fun z => Q z i) ∘ graphField F) y = 0 := by
      rw [grad,b,fderiv_fun_const]
      rfl
    exact eq_neg_of_add_eq_zero_left (hy.symm.trans t)
  filter_upwards [eventually_all.mpr z] with y hy using funext hy

variable [DecidableEq J]

theorem solve_partial (h : ContDiffAt ℝ ∞ Q (graphField F x)) (e : ContDiffAt ℝ ∞ F x)
    (w : Q ∘ graphField F =ᶠ[𝓝 x] fun _ => 0)
    (d : (jacobianOn Sum.inl Q (graphField F x)).det ≠ 0) (k : A) :
    vectorPartial k F =ᶠ[𝓝 x] fun y =>
      - ((jacobianOn Sum.inl Q (graphField F y))⁻¹ *ᵥ vectorPartial (.inr k) Q (graphField F y)) := by
  have r (i j : J) : ContDiffAt ℝ ∞ (fun z => jacobianOn Sum.inl Q z i j) (graphField F x) :=
    grad_at (contDiffAt_pi.mp h i) (.inl j)
  have m := (graphField_smooth e).continuousAt.eventually ((Atlas.det_smooth r).continuousAt.eventually_ne d)
  filter_upwards [equation_partial h e w k,m] with y hy dy
  have t := congrArg (fun v => (jacobianOn Sum.inl Q (graphField F y))⁻¹ *ᵥ v) hy
  simpa only [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr dy),
    one_mulVec,mulVec_neg] using t

end KSVacuum.Perturbed.Variance.Roots
