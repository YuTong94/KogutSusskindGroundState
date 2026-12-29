import KSVacuum.MicroLocalDomain
import Mathlib.Analysis.Complex.Liouville

/-!
# Dimension-free Cauchy estimates along two simultaneous perturbations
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
variable {v w : Input N M} {f : Source N M} {R L : ℝ}

def spanRadius (r k l L : ℝ) := margin r k l / L

theorem spanRadius_pos (s : Small r) (a : k < l) (p : 0 < L) :
    0 < spanRadius r k l L := div_pos (margin_pos s a) p

theorem Box.line (h : Box r k x) (s : Small r) (a : k < l) (p : 0 < L)
    (b : ‖v‖ ≤ L) {z : ℂ} (hz : ‖z‖ ≤ spanRadius r k l L) :
    Box r l (x + z • v) := by
  apply h.perturb s a
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans ((le_div_iff₀ p).mp hz)

theorem along_deriv (x v : Input N M) (z : ℂ)
    (d : ContDiffAt ℂ ∞ f (x+z • v)) :
    HasDerivAt (fun u : ℂ => f (x + u • v)) (fderiv ℂ f (x+z • v) v) z := by
  have b : HasDerivAt (fun u : ℂ => x + u • v) v z := by
    simpa only [one_smul] using ((hasDerivAt_id' z).smul_const v).const_add x
  exact (d.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z b

theorem cauchy_two (h : 0 < R)
    (d : ∀ z : ℂ, ‖z‖ ≤ R → ContDiffAt ℂ ∞ f (x+z • v))
    (e : ∀ z : ℂ, ‖z‖ ≤ R → ContDiffAt ℂ ∞ f (y+z • w))
    (b : ∀ z : ℂ, ‖z‖ ≤ R → ‖f (x+z • v)-f (y+z • w)‖ ≤ C) :
    ‖fderiv ℂ f x v - fderiv ℂ f y w‖ ≤ C / R := by
  let g (z : ℂ) := f (x+z • v)-f (y+z • w)
  have a (z : ℂ) (hz : ‖z‖ ≤ R) :
      HasDerivAt g (fderiv ℂ f (x+z • v) v - fderiv ℂ f (y+z • w) w) z :=
    (along_deriv x v z (d z hz)).sub (along_deriv y w z (e z hz))
  have u : DifferentiableOn ℂ g (closedBall 0 R) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact (a z hz).differentiableAt.differentiableWithinAt
  have p := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h
    (u.diffContOnCl_ball subset_rfl) (fun z hz => b z (by
      rw [mem_sphere,dist_zero_right] at hz
      exact hz.le))
  simpa only [(a 0 (by simpa using h.le)).deriv,zero_smul,add_zero] using p

end KSVacuum.Physical.MicroEuler.Locality
