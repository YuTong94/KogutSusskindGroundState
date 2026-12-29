import KSVacuum.VarianceGradient
import KSVacuum.HessianChartNext

/-!
# Removing the last labelled direction from a mixed derivative
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}

theorem at_empty (f : (I → ℝ) → ℝ) (x : I → ℝ) (j : Fin 0 → I) : entry f x j = f x := by
  simp [entry]

theorem grad_at (h : ContDiffAt ℝ ∞ f x) (i : I) : ContDiffAt ℝ ∞ (grad i f) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := axis i))

theorem at_snoc (h : ContDiffAt ℝ ∞ f x) (j : Fin n → I) (i : I) :
    entry f x (Fin.snoc (α := fun _ => I) j i) = entry (grad i f) x j := by
  let L := ContinuousLinearMap.apply ℝ ℝ (axis i)
  change _ = entry (L ∘ fderiv ℝ f) x j
  rw [entry,entry,iteratedFDeriv_succ_apply_right,
    L.iteratedFDeriv_comp_left (h.fderiv_right (m := ∞) (by simp)) (by simp)]
  have a : Fin.init (fun u => axis (Fin.snoc (α := fun _ => I) j i u)) =
      fun b => axis (j b) := by
    ext a b
    simp [Fin.init]
  rw [a,Fin.snoc_last]
  rfl

theorem at_last (h : ContDiffAt ℝ ∞ f x) (j : Fin (n+1) → I) :
    entry f x j = entry (grad (j (Fin.last n)) f) x (Fin.init j) := by
  rw [← at_snoc h,Fin.snoc_init_self]

theorem last_product (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (j : Fin (n+1) → I) :
    entry (fun y => f y * g y) x j =
      entry (fun y => grad (j (Fin.last n)) f y * g y) x (Fin.init j) +
      entry (fun y => f y * grad (j (Fin.last n)) g y) x (Fin.init j) := by
  let i := j (Fin.last n)
  have e : grad i (fun y => f y * g y) =ᶠ[𝓝 x]
      (fun y => grad i f y * g y) + (fun y => f y * grad i g y) := by
    filter_upwards [(hf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      (hg.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y p q
    simp only [grad,Pi.add_apply,fderiv_fun_mul (p.differentiableAt (by simp))
      (q.differentiableAt (by simp))]
    change f y * (fderiv ℝ g y) (axis i) + g y * (fderiv ℝ f y) (axis i) = _
    ring
  rw [at_last (hf.mul hg),← entry_add (Fin.init j)
    (((grad_at hf i).mul hg).of_le (by simp)) ((hf.mul (grad_at hg i)).of_le (by simp))]
  rw [entry,entry,(e.iteratedFDeriv ℝ n).eq_of_nhds]

end KSVacuum.Hessian.Coordinates
