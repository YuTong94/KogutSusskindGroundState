import KSVacuum.UniformCube

/-!
# A stationary point minimizes throughout the original product cube
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
open Metric intervalIntegral
variable {A : ℝ → Mat I} {R : ℝ} {x y : I → ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {t : ℝ}
variable {u : I → ℝ}

namespace Family
variable (h : Family G α c M V k R L Q)
include h

omit h in
theorem segment_mem (hu : u ∈ closedBall 0 R) (hx : x ∈ closedBall 0 R)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : u + t • (x-u) ∈ closedBall 0 R := by
  have e : u + t • (x-u) = (1-t) • u + t • x := by
    rw [sub_smul,smul_sub,one_smul]
    abel
  rw [e]
  exact convex_closedBall (0 : I → ℝ) R hu hx (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem minimum (d : ∀ x ∈ closedBall 0 R, HasFDerivAt E (dual (F x)) x)
    (g : ∀ x ∈ closedBall 0 R, HasFDerivAt F (linear (Q x)) x)
    (hu : u ∈ closedBall 0 R) (e : F u = 0) (hx : x ∈ closedBall 0 R) :
    E u + c/2 * ∑ i, (x i - u i)^2 ≤ E x := by
  let y := x-u
  let P := fun z => Q (u+z)
  let A := weighted P y
  have reg : Regular A := by
    intro i j
    have p : ContinuousOn (fun t : ℝ => P (t • y) i j) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact (h.entry i j).comp (f:=fun t : ℝ => u+t • y)
        (by fun_prop) (fun _ ht => segment_mem hu hx ht)
    exact (show Continuous (fun t : ℝ => weight t) by unfold weight; fun_prop).continuousOn.mul p
  have l : Lower (integral A) c := by
    apply averaged_lower reg
    intro t ht z
    change weight t*c * _ ≤ form (weight t • Q (u+t • y)) z
    rw [form_scale,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h.control _ (segment_mem hu hx ht)).positive z)
      (weight_range ht).1
  have p (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (primitive (fun z => E (u+z)) (fun z => F (u+z)) y) (form (A t) y) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have v := segment_mem hu hx ht
    exact primitive_derivative (Q:=P) (translate_derivative (d _ v)) (translate_derivative (g _ v))
  have a := integral_eq_sub_of_hasDerivAt p (reg.form y).intervalIntegrable
  have b : c * ∑ i, (x i - u i)^2 ≤ form (integral A) y := l y
  rw [integral_form reg,a] at b
  have z : u+y = x := by unfold y; abel
  simp only [primitive,one_smul,sub_self,zero_mul,add_zero,zero_smul,z,e,map_zero,mul_zero] at b
  linarith only [b]

end Family
end KSVacuum.Hessian
