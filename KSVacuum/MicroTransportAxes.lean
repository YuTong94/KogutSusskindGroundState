import KSVacuum.MicroEulerHamilton

/-!
# Recovering a real tangent vector from angular momenta
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}

theorem imaginary_project (q : ℍ) (h : q.re = 0) :
    ∑ i : Fin 3, (4*⟪q,Atlas.gen i⟫) • Atlas.gen i = q := by
  ext <;> simp [Fin.sum_univ_three,Quaternion.inner_def,Atlas.gen,Atlas.axisQ,h] <;> ring

theorem axis_project {u w : ℍ} (hu : ‖u‖ = 1) (b : ⟪u,w⟫ = 0) :
    ∑ i : Fin 3, (4*⟪w,Atlas.gen i*u⟫) • (Atlas.gen i*u) = w := by
  have h : (w*star u).re = 0 := (real_inner_comm u w).trans b
  simp only [moment_body,← smul_mul_assoc,← sum_mul,imaginary_project _ h,
    mul_assoc,star_unit hu,mul_one]

theorem angular_project (Y : State N M) (w : RealField N M)
    (h : ∀ e, ⟪actual Y e,w e⟫ = 0) :
    ∑ e, ∑ i, (4*⟪w e,Atlas.gen i * actual Y e⟫) • basisAt Y e i = w := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,basisAt]
  rw [sum_eq_single j]
  · simp only [ite_true]
    exact axis_project (actual_unit Y j) (h j)
  · intro k _ hk
    simp [Ne.symm hk]
  simp

end KSVacuum.Physical.MicroEuler
