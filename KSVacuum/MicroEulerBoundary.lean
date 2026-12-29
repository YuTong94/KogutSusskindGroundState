import KSVacuum.MicroEulerRate

/-!
# Dirichlet uniqueness and the two-sided time factor for paths with common endpoints
-/

noncomputable section
open MeasureTheory Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {p q w z f : C(I,E)} {A B : E}

theorem Rate.boundary (d : Rate p w) (h : Rate w f) (a : p 0 = A) (b : p 1 = B) :
    w = velocity A B f := by
  have e : primitive w 1 = B-A := by
    rw [← a,← b]
    exact d.integrate 0 1 zero_le_one
  rw [h.recover,position,primitive_add,_root_.add_apply,primitive_constant,
    show ((1:I):ℝ) = 1 by rfl,one_smul] at e
  have r := eq_sub_of_add_eq e
  conv_lhs => rw [h.recover,position,r,map_sub]
  rw [velocity,correction]
  abel

omit [CompleteSpace E] in
theorem Rate.sub (d : Rate p w) (h : Rate q z) : Rate (p-q) (w-z) :=
  fun t => (d t).sub (h t)

theorem boundary_factor {c t r : ℝ} (u : c ≤ r*t) (v : c ≤ r*(1-t))
    (h : 0 ≤ t) (k : t ≤ 1) : c ≤ 2*r*t*(1-t) := by
  linarith only [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr k),
    mul_le_mul_of_nonneg_right v h]

theorem Rate.compare (d : Rate p w) (h : Rate q z) (a : p 0 = q 0) (b : p 1 = q 1)
    (t : I) : ‖p t - q t‖ ≤ 2*‖w-z‖ * (t:ℝ) * (1-t) := by
  have u := (d.sub h).change 0 t t.2.1
  have v := (d.sub h).change t 1 t.2.2
  simp only [_root_.sub_apply,a,b,sub_self,sub_zero,zero_sub,norm_neg,
    show ((0:I):ℝ) = 0 by rfl,show ((1:I):ℝ) = 1 by rfl] at u v
  exact boundary_factor u v t.2.1 t.2.2

end KSVacuum.Physical.MicroEuler
