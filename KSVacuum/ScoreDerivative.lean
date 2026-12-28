import KSVacuum.IntegratedShift

/-!
# One-coordinate differentiation of the perturbed Gaussian density
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {P D : (I → ℝ) → ℝ} {v : ℝ}

def tilted (z v : ℝ) (V : (I → ℝ) → ℝ) :=
  weight z (fun x => v*V x)

theorem Direction.score (h : Direction i V D) (z v : ℝ) :
    Direction i (tilted z v V)
      (fun x => (-x i/z - v*D x) * tilted z v V x) := by
  intro x t
  have l : HasDerivAt (fun s : ℝ => ∑ j, (x + Pi.single i s : I → ℝ) j ^ 2)
      (2 * (x i+t)) t := by
    simp_rw [shifted]
    have k := ((((hasDerivAt_id' t).const_mul (2*x i)).add
      ((hasDerivAt_id' t).pow 2)).const_add (∑ j, x j ^ 2))
    convert k using 1
    norm_num
    ring
  have p := (((l.neg.div_const (2*z)).sub ((h x t).const_mul v))).exp
  unfold tilted weight
  convert p using 1
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply,Pi.single_eq_same]
  ring

end KSVacuum.Perturbed
