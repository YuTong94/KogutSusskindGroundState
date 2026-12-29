import KSVacuum.MicroTransportRate
import KSVacuum.MicroTransportSuperposition
import KSVacuum.MicroTransportAverage

/-!
# Regularization of the first transport source by averaging the derivative along the orbit
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
variable {r : ℝ} {x : Input N M}

abbrev Source (N M : ℕ) := Input N M → ℂ

def transported (r : ℝ) (f : Source N M) (x : Input N M) :=
  onPaths f (track r x)

def alongD (r : ℝ) (f : Source N M) (x : Input N M) :=
  sectionL (onPaths (fderiv ℂ f) (track r x)) (trackSpeed r x)

def regularized (r : ℝ) (f : Source N M) (x : Input N M) :=
  hardyL (alongD r f x)

def initialCoeff (r : ℝ) (f : Source N M) (x : Input N M) :=
  pathSum (regularized r f x)

def nextCoeff (r : ℝ) (j : ℕ) (f : Source N M) (x : Input N M) :=
  pathSum (timesL (clockPow j) (transported r f x))

variable {f : Source N M} (u : Small r) (h : x ∈ admissibleSet N M r)
  (d : ∀ t, ContDiffAt ℂ ∞ f (track r x t))
include d

theorem transported_apply (t : I) : transported r f x t = f (track r x t) :=
  onPaths_val (fun i => (d i).continuousAt) t

theorem alongD_apply (t : I) :
    alongD r f x t = fderiv ℂ f (track r x t) (trackSpeed r x t) := by
  rw [alongD,sectionL_apply,onPaths_val (p := track r x)
    (fun i => ((d i).fderiv_right (m := 0) (by simp)).continuousAt)]

include u h

theorem transported_rate : Rate (transported r f x) (alongD r f x) := by
  intro t
  have c := ((d t).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have w := track_rate u h t
  rw [alongD_apply d]
  have q : HasFDerivAt f ((fderiv ℂ f (track r x t)).restrictScalars ℝ)
      (extend (track r x) t) := by rw [extend_val]; exact c
  refine (q.comp_hasDerivWithinAt (t:ℝ) w).congr_of_mem ?_ t.2
  intro v _
  exact transported_apply d (Set.projIcc 0 1 zero_le_one v)

theorem regularized_identity (t : I) :
    (t:ℝ) • regularized r f x t = f (track r x t) - f (x.1,x.1,0) := by
  have b := (transported_rate u h d).integrate 0 t t.2.1
  rw [transported_apply d,transported_apply d,track_start u h] at b
  rw [regularized,hardyL_identity]
  exact b

end KSVacuum.Physical.MicroEuler
