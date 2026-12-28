import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# A balanced real vector in a near-maximizing two-plane

A half-circle joins a unit vector to its negative. The signed difference
of the squared norms of the positive and negative parts is continuous.
The parallelogram identity gives their sum at the crossing.
-/

noncomputable section
open Real
namespace KSVacuum.Transfer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def circle (u v : E) (t : ℝ) := cos t • u + sin t • v

theorem circle_unit {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : inner ℝ u v = 0) (t : ℝ) : ‖circle u v t‖ = 1 := by
  have e : ‖circle u v t‖^2 = 1 := by
    rw [circle, norm_add_sq_real, norm_smul, norm_smul, hu, hv, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, ho]
    linarith [cos_sq_add_sin_sq t]
  nlinarith [norm_nonneg (circle u v t)]

theorem circle_test {u v : E} {K : E →L[ℝ] E} {z : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0)
    (he : K u = u) (hf : K v = z • v) (hz : z ≤ 1) (t : ℝ) :
    z ≤ inner ℝ (circle u v t) (K (circle u v t)) := by
  have ho' : inner ℝ v u = 0 := (real_inner_comm u v).trans ho
  simp only [circle, map_add, map_smul, he, hf, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, ho, ho', real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, sq_abs, mul_one, hu, hv]
  linarith [congrArg (z * ·) (cos_sq_add_sin_sq t), mul_le_of_le_one_left (sq_nonneg (cos t)) hz]

variable [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]

theorem sign_norms {f : E} (hu : ‖f‖ = 1) (hb : ‖f⁺‖^2 - ‖f⁻‖^2 = 0) :
    ‖f⁺‖^2 = 1/2 ∧ ‖f⁻‖^2 = 1/2 := by
  have e := parallelogram_law_with_norm ℝ f⁺ f⁻
  rw [posPart_add_negPart, posPart_sub_negPart, norm_abs_eq_norm, hu] at e
  constructor <;> linarith

theorem balanced_angle (u v : E) :
    ∃ t, ‖(circle u v t)⁺‖^2 - ‖(circle u v t)⁻‖^2 = 0 := by
  let g := fun t => ‖(circle u v t)⁺‖^2 - ‖(circle u v t)⁻‖^2
  have hc : Continuous (circle u v) :=
    (continuous_cos.smul continuous_const).add (continuous_sin.smul continuous_const)
  have hg : Continuous g :=
    ((continuous_posPart.comp hc).norm.pow 2).sub ((continuous_negPart.comp hc).norm.pow 2)
  have h : g π = -g 0 := by
    simp [g,circle, posPart_neg, negPart_neg]
  have hh : (0:ℝ) ∈ Set.uIcc (g 0) (g π) := by
    rw [h, Set.mem_uIcc]
    rcases le_total (g 0) 0 with ht | ht
    · exact .inl ⟨ht,by linarith⟩
    · exact .inr ⟨by linarith,ht⟩
  obtain ⟨t,_,ht⟩ := intermediate_value_uIcc (a := 0) (b := π) hg.continuousOn hh
  exact ⟨t,ht⟩

theorem balanced_test {u v : E} {K : E →L[ℝ] E} {z : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : inner ℝ u v = 0)
    (he : K u = u) (hf : K v = z • v) (hz : z ≤ 1) :
    ∃ f : E, ‖f‖ = 1 ∧ ‖f⁺‖^2 = 1/2 ∧ ‖f⁻‖^2 = 1/2 ∧ z ≤ inner ℝ f (K f) := by
  obtain ⟨t,h⟩ := balanced_angle u v
  have he' := circle_unit hu hv ho t
  obtain ⟨hp,hn⟩ := sign_norms he' h
  exact ⟨circle u v t, he',hp,hn,circle_test hu hv ho he hf hz t⟩

end KSVacuum.Transfer
