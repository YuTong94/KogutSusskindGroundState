import KSVacuum.CubeMinimum

/-!
# Uniformly localized averages of Hessians on arbitrary joining segments
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian

open Cube.Matrix Matrix Metric intervalIntegral
variable {I : Type} [Fintype I]
variable {α c M V L R η B U D : ℝ} {k : ℕ} {G : Grid I} {u v : I → ℝ}
  {Q : (I → ℝ) → Mat I} {F : (I → ℝ) → (I → ℝ)}
  {H : Mat I} {A : ℝ → Mat I}

theorem integral_lower (h : Regular A) (q : ∀ t ∈ Set.Icc (0:ℝ) 1, Lower (A t) c) :
    Lower (integral A) c := by
  intro x
  change c * _ ≤ form (integral A) x
  rw [integral_form h]
  have e := integral_mono_on (μ := MeasureTheory.volume) zero_le_one (f := fun _ => c * ∑ i, (x i)^2)
    intervalIntegrable_const (h.form x).intervalIntegrable (fun t ht => q t ht x)
  simpa using e

def joining (Q : (I → ℝ) → Mat I) (u v : I → ℝ) (t : ℝ) := Q (v + t • (u-v))

def meanHessian (Q : (I → ℝ) → Mat I) (u v : I → ℝ) := integral (joining Q u v)

namespace Family
variable (h : Family G α c M V k R L Q) (a : u ∈ closedBall 0 R) (b : v ∈ closedBall 0 R)
include h a b

theorem joining_regular : Regular (joining Q u v) := by
  intro i j
  rw [Set.uIcc_of_le zero_le_one]
  exact (h.entry i j).comp (f := fun t : ℝ => v+t • (u-v))
    (by fun_prop) (fun _ ht => segment_mem b a ht)

theorem mean_localized : Localized G α c M (meanHessian Q u v) := by
  have reg := h.joining_regular a b
  refine ⟨h.center.exponent,h.center.gap,h.center.size,integral_bound reg ?_,
    integral_lower reg ?_⟩
  · exact fun _ ht => (h.control _ (segment_mem b a ht)).localize
  · exact fun _ ht => (h.control _ (segment_mem b a ht)).positive

end Family

end KSVacuum.Hessian
