import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The local double commutator for a kinetic energy

Use a finite family of directional curves through a configuration. For
orthonormal geodesics their summed second derivatives are the Laplacian.
The identity only uses the product rule and holds for any such curves.
-/

noncomputable section
namespace KSVacuum
namespace Directions

theorem second_product {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (s : ℝ) :
    deriv (deriv (f*g)) s = deriv (deriv f) s * g s + 2 * deriv f s * deriv g s +
      f s * deriv (deriv g) s := by
  have h := hf.differentiable (by norm_num)
  have k := hg.differentiable (by norm_num)
  have h' := hf.differentiable_deriv_two
  have k' := hg.differentiable_deriv_two
  have e : deriv (f*g) = deriv f * g + f * deriv g :=
    funext fun t => deriv_mul (h t) (k t)
  rw [e, deriv_add ((h'.mul k) s) ((h.mul k') s), deriv_mul (h' s) (k s),
    deriv_mul (h s) (k' s)]
  ring

theorem second_nested {d f : ℝ → ℝ} (hd : ContDiff ℝ 2 d) (hf : ContDiff ℝ 2 f) (s : ℝ) :
    deriv (deriv (d * (d*f))) s + d s ^ 2 * deriv (deriv f) s -
      2 * d s * deriv (deriv (d*f)) s = 2 * (deriv d s)^2 * f s := by
  have hdf : ContDiff ℝ 2 (d*f) := hd.mul hf
  rw [second_product hd hdf, second_product hd hf, deriv_mul (hd.differentiable (by norm_num) s)
    (hf.differentiable (by norm_num) s), Pi.mul_apply]
  ring

end Directions

variable {Ω ι : Type*} [Fintype ι]

structure Directions (ι Ω : Type*) where
  curve : ι → ℝ → Ω
  point : Ω
  at_zero : ∀ i, curve i 0 = point

namespace Directions
variable (v : Directions ι Ω)

def Regular (f : Ω → ℝ) : Prop := ∀ i, ContDiff ℝ 2 (f ∘ v.curve i)

def gradientSq (f : Ω → ℝ) : ℝ := ∑ i, (deriv (f ∘ v.curve i) 0)^2

def laplace (f : Ω → ℝ) : ℝ := ∑ i, deriv (deriv (f ∘ v.curve i)) 0

def hamiltonian (κ : ℝ) (V f : Ω → ℝ) : ℝ :=
  -(κ/2) * v.laplace f + V v.point * f v.point

def double (κ : ℝ) (V d f : Ω → ℝ) : ℝ :=
  2 * d v.point * v.hamiltonian κ V (d*f) - d v.point^2 * v.hamiltonian κ V f -
    v.hamiltonian κ V (d * (d*f))

theorem laplace_nested {d f : Ω → ℝ} (hd : v.Regular d) (hf : v.Regular f) :
    v.laplace (d * (d*f)) + d v.point ^ 2 * v.laplace f -
      2 * d v.point * v.laplace (d*f) = 2 * v.gradientSq d * f v.point := by
  simp only [laplace, gradientSq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e := second_nested (hd i) (hf i) 0
  simp only [Function.comp_apply, v.at_zero] at e
  exact e

theorem double_formula (κ : ℝ) (V : Ω → ℝ) {d f : Ω → ℝ} (hd : v.Regular d) (hf : v.Regular f) :
    v.double κ V d f = κ * v.gradientSq d * f v.point := by
  simp only [double, hamiltonian, Pi.mul_apply]
  linarith only [congrArg (fun a => κ*a) (v.laplace_nested hd hf)]

def insertion (δ α : ℝ) (P : Ω → ℝ) (x : Ω) := Real.exp (-(α*δ/2) * P x)

omit [Fintype ι] in
theorem insertion_regular (δ α : ℝ) {P : Ω → ℝ} (hp : v.Regular P) :
    v.Regular (insertion δ α P) := by
  intro i
  exact (contDiff_const.mul (hp i)).exp

theorem insertion_gradient (δ α : ℝ) {P : Ω → ℝ} (hp : v.Regular P) :
    v.gradientSq (insertion δ α P) =
    α^2 * δ^2 / 4 * (insertion δ α P v.point)^2 * v.gradientSq P := by
  rw [gradientSq, gradientSq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h : HasDerivAt (insertion δ α P ∘ v.curve i)
      (Real.exp (-(α*δ/2)*(P ∘ v.curve i) 0) * (-(α*δ/2) * deriv (P ∘ v.curve i) 0)) 0 :=
    ((((hp i).differentiable (by norm_num) 0).hasDerivAt).const_mul _).exp
  rw [h.deriv, Function.comp_apply, v.at_zero, insertion]
  ring

theorem double_insertion (κ δ α : ℝ) (V : Ω → ℝ) {P f : Ω → ℝ}
    (hp : v.Regular P) (hf : v.Regular f) :
    v.double κ V (insertion δ α P) f =
      α^2 * δ^2 / 4 * (κ * v.gradientSq P) * Real.exp (-α*δ * P v.point) * f v.point := by
  rw [v.double_formula κ V (v.insertion_regular δ α hp) hf, v.insertion_gradient δ α hp,
    insertion, sq (Real.exp _), ← Real.exp_add, show -(α*δ/2) * P v.point +
    -(α*δ/2) * P v.point = -α*δ * P v.point by ring]
  ring

end Directions
end KSVacuum
