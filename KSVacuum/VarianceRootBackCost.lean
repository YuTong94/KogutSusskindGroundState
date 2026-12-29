import KSVacuum.VarianceRootJointCost
import KSVacuum.VarianceRootBlend

/-!
# Bounds for an inverse varying jointly with parameters and a target
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}
variable {I : Type} [Fintype I] {x : I → ℝ} {T : E → (I → ℝ) → ℝ}

open Matrix

theorem cost_local_solution [CompleteSpace E] {S : Set (I → ℝ)}
    {g : E × (I → ℝ) → I → ℝ} {f : E → I → ℝ}
    (a : Costed K (z,x) g) (e : g (z,x) = 0) (b : 0 ≤ B) (c : ‖x‖ ≤ C)
    (m : S ∈ 𝓝 x) (q : ∀ᶠ y in 𝓝 z, ∀ v ∈ S, g (y,v) = 0 → f y = v)
    (h : ∀ v, ‖v‖ ≤ B * ‖fderiv ℝ (fun w => g (z,w)) x v‖) :
    Costed (implicitCost K B C) z f := by
  let u := fun w => g (z,w)
  have l : ∀ v, ‖v‖ ≤ B * ‖jacD u x *ᵥ v‖ := by
    intro v
    rw [← linear_apply,jacD_linear]
    exact h v
  have d := HasFDerivAt.comp (𝕜 := ℝ) (g := g) (f := fun w => (z,w)) x
    (a.smooth.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right z x)
  have i : (fderiv ℝ g (z,x) ∘L ContinuousLinearMap.inr ℝ E (I → ℝ)).IsInvertible := by
    rw [← d.fderiv,← jacD_linear]
    exact (linear_inverse (isUnit_iff_ne_zero.mpr (unit_of_lower l))).1
  have r : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let v := a.smooth.implicitFunction r i
  have ve : v z = x := a.smooth.implicitFunction_apply_self r i
  have vs : ContDiffAt ℝ ∞ v z := a.smooth.contDiffAt_implicitFunction r i
  have law : ∀ᶠ y in 𝓝 z, g (y,v y) = 0 :=
    (a.smooth.eventually_apply_implicitFunction r i).mono fun _ hy => hy.trans e
  have h₀ : Costed K (z,v z) g := by rw [ve]; exact a
  have h₁ : ∀ w, ‖w‖ ≤ B * ‖fderiv ℝ u (v z) w‖ := by rw [ve]; exact h
  have hv := cost_implicit (u := v) (C := C) h₀ vs (by rw [ve]; exact c) b law h₁
  apply hv.replace
  have j : ∀ᶠ y in 𝓝 z, v y ∈ S := vs.continuousAt.eventually
    (show ∀ᶠ y in 𝓝 (v z), y ∈ S from by rw [ve]; exact m)
  filter_upwards [law,j,q] with y hy jy qy
  exact qy _ jy hy

def omitTarget (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ((E × F) × F) →L[ℝ] E × F :=
  ((ContinuousLinearMap.fst ℝ E F).comp (ContinuousLinearMap.fst ℝ (E × F) F)).prod
    (ContinuousLinearMap.snd ℝ (E × F) F)

theorem omit_target_norm : ‖omitTarget E F‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul,Prod.norm_def]
  exact max_le ((norm_fst_le y.1).trans (norm_fst_le y)) (norm_snd_le y)

def inverseFamilyCost (K : ℕ → ℝ) (B C D : ℝ) :=
  implicitCost (fun n => K n + max D 1) B C

theorem cost_back [CompleteSpace E] {S : Set (I → ℝ)}
    {f : E → (I → ℝ) → I → ℝ} {w : I → ℝ}
    (a : Costed K (z,w) f.uncurry) (e : f z w = x) (b : 0 ≤ B)
    (c : ‖w‖ ≤ C) (d : ‖x‖ ≤ D) (m : S ∈ 𝓝 w)
    (i : ∀ᶠ y in 𝓝 z, Set.InjOn (f y) S)
    (h : ∀ v, ‖v‖ ≤ B * ‖fderiv ℝ (f z) w v‖) :
    Costed (inverseFamilyCost K B C D) (z,x) (fun y => back (f y.1) S y.2) := by
  have j : Costed (fun n => K n + max D 1) ((z,x),w)
      (fun y => f y.1.1 y.2 - y.1.2) :=
    (Costed.pre (x := ((z,x),w)) (omitTarget E (I → ℝ)) a omit_target_norm).sub
      (((Costed.ident d).second z).first w)
  apply cost_local_solution j (sub_eq_zero.mpr e) b c m
  · have p : ∀ᶠ y : E × (I → ℝ) in 𝓝 (z,x), Set.InjOn (f y.1) S :=
      (continuous_fst.tendsto (z,x)).eventually i
    filter_upwards [p] with y hy
    intro v hv he
    change f y.1 v - y.2 = 0 at he
    rw [← sub_eq_zero.mp he]
    exact back_eq hy hv
  · simp only [fderiv_sub_const]
    exact h

end KSVacuum.Perturbed.Variance.Roots
