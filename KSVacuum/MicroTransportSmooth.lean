import KSVacuum.MicroTransportIntegrand

/-!
# Smooth dependence of the characteristic integrals on complex data
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
variable {r : ℝ} {x : Input N M}

variable {f : Source N M} (u : Small r) (h : x ∈ admissibleSet N M r)
  (d : ∀ t, ContDiffAt ℂ ∞ f (track r x t))
include d u h

theorem transported_smooth : ContDiffAt ℂ ∞ (transported r f) x :=
  (onPaths_smooth d).comp x ((track_smooth u h).of_le le_top)

theorem alongD_smooth : ContDiffAt ℂ ∞ (alongD r f) x := by
  have e : ∀ t, ContDiffAt ℂ ∞ (fderiv ℂ f) (track r x t) :=
    fun t => (d t).fderiv_right (by simp)
  have b := (onPaths_smooth e).comp x ((track_smooth u h).of_le le_top)
  exact (sectionL.contDiff.contDiffAt.comp x b).clm_apply ((trackSpeed_smooth u h).of_le le_top)

theorem regularized_smooth : ContDiffAt ℂ ∞ (regularized r f) x :=
  hardyL.contDiff.contDiffAt.comp x (alongD_smooth u h d)

theorem initialCoeff_smooth : ContDiffAt ℂ ∞ (initialCoeff r f) x :=
  pathSum.contDiff.contDiffAt.comp x (regularized_smooth u h d)

theorem nextCoeff_smooth (j : ℕ) : ContDiffAt ℂ ∞ (nextCoeff r j f) x :=
  pathSum.contDiff.contDiffAt.comp x
    ((timesL (E := ℂ) (clockPow j)).contDiff.contDiffAt.comp x (transported_smooth u h d))

end KSVacuum.Physical.MicroEuler
