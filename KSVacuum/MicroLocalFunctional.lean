import KSVacuum.MicroLocalTame

/-!
# Integration of scalar paths with pointwise uniform locality
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}

theorem functional (L : C(I,ℂ) →L[ℂ] ℂ) {P : Input N M → C(I,ℂ)}
    (d : 0 ≤ C) (u : 0 < p)
    (sm : ∀ ⦃x⦄, Box r k x → ContDiffAt ℂ ∞ (fun y => L (P y)) x)
    (b : ∀ ⦃x⦄, Box r k x → ∀ t, ‖P x t‖ ≤ C)
    (w : ∀ ⦃x y n⦄, Box r k x → Box r k y → Agree a n x y →
      ∀ t, ‖P x t - P y t‖ ≤ D*p^n) :
    Tame r k p a (‖L‖*max C D) (fun x => L (P x)) := by
  have h := d.trans (le_max_left C D)
  refine ⟨mul_nonneg (norm_nonneg L) h,sm,?_,?_⟩
  · intro x hx
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousMap.norm_le _ h).mpr fun t => (b hx t).trans (le_max_left ..)) (norm_nonneg L))
  intro x y n hx hy j
  rw [← map_sub,mul_assoc]
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  have z := pow_nonneg u.le n
  exact (ContinuousMap.norm_le _ (mul_nonneg h z)).mpr fun t =>
    (w hx hy j t).trans (mul_le_mul_of_nonneg_right (le_max_right ..) z)

def startL : C(I,ℂ) →L[ℂ] ℂ := pathSum.comp hardyL

def rowL (j : ℕ) : C(I,ℂ) →L[ℂ] ℂ := pathSum.comp (timesL (clockPow j))

end KSVacuum.Physical.MicroEuler.Locality
