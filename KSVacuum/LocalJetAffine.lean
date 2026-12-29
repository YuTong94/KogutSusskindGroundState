import KSVacuum.LocalJetIntegralBounds
import KSVacuum.MorseWell

/-!
# Spatial estimates along affine radial paths and the two Hessian labels
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {t : ℝ} {u : I → ℝ}

theorem affine_grad (h : ContDiffAt ℝ ∞ f (u + t • x)) (k : I) :
    grad k (fun y => f (u + t • y)) =ᶠ[𝓝 x] fun y => t * grad k f (u + t • y) := by
  let a : (I → ℝ) → (I → ℝ) := fun y => u + t • y
  have d (y) : HasFDerivAt a (t • ContinuousLinearMap.id ℝ (I → ℝ)) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul t).const_add u
  filter_upwards [(d x).continuousAt.eventually
    ((h.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp))] with y b
  have e := (b.differentiableAt (by simp)).hasFDerivAt.comp y (d y)
  change fderiv ℝ (f ∘ a) y (axis k) = _
  rw [e.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (a y) (t • axis k) = _
  rw [map_smul]
  rfl

theorem affine_entry (h : ContDiffAt ℝ ∞ f (u + t • x)) (j : Fin n → I) :
    entry (fun y => f (u + t • y)) x j = t^n * entry f (u + t • x) j := by
  induction n generalizing f with
  | zero => simp only [at_empty,pow_zero,one_mul]
  | succ n ih =>
    have a : ContDiffAt ℝ ∞ (fun y : I → ℝ => u + t • y) x := by fun_prop
    have q := grad_at h (j (Fin.last n))
    rw [at_last (show ContDiffAt ℝ ∞ (fun y => f (u + t • y)) x from h.comp x a),at_last h,entry,
      ((affine_grad h (j (Fin.last n))).iteratedFDeriv ℝ n).eq_of_nhds,← entry,
      entry_scale (show ContDiffAt ℝ ∞ (fun y => grad (j (Fin.last n)) f (u + t • y)) x from
        q.comp (g := grad (j (Fin.last n)) f) x a),ih q,pow_succ']
    ring

theorem Test.affine (a : Test (u + t • x) n w B f) (b : |t| ≤ 1) :
    Test x n w B (fun y => f (u + t • y)) := by
  have m (r : ℕ) (j : Fin r → I) :
      |entry (fun y => f (u + t • y)) x j| ≤ |entry f (u + t • x) j| := by
    rw [affine_entry a.smooth,abs_mul,abs_pow]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) b)
  exact ⟨a.smooth.comp (f := fun y => u + t • y) x (by fun_prop),a.pos,
    fun r e j => (m r j).trans (a.bound r e j),fun r e j k => (m r j).trans (a.leg r e j k)⟩

theorem Spatial.hessian (h : Spatial G α (n+2) B x f) :
    MatrixTest G (α/2) n B x (matrix f) := by
  intro i j
  apply ((h.anchored le_rfl i).separate j).congr
  have a := h.smooth.fderiv_right (m := ∞) (by simp)
  filter_upwards [(a.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y hy
  let L := ContinuousLinearMap.apply ℝ ℝ (axis i)
  change matrix f y i j = fderiv ℝ (L ∘ fderiv ℝ f) y (axis j)
  rw [(L.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

end KSVacuum.Hessian.Coordinates
