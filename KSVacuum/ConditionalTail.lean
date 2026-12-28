import KSVacuum.FreeCoordinate

/-!
# A relative estimate for adding one more coordinate constraint
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

def cut (S : Set (I → ℝ)) (i : I) (R : ℝ) := S ∩ {x | |x i| ≤ R}

def loss (z R : ℝ) := 2*exp (-(R^2)/(4*z))

theorem loss_pos (z R : ℝ) : 0 < loss z R := by unfold loss; positivity

theorem cost (hz : 0 < z) (hr : 0 ≤ R) (hl : 4*L*z ≤ R) :
    exp (-(R*R/z)) * (2*charge z L R) ≤ loss z R := by
  rw [loss,charge,mul_left_comm,← exp_add,mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2),
    exp_le_exp]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hl hr]

omit [Fintype I] [DecidableEq I] in
theorem cut_measurable (h : MeasurableSet S) (i : I) (R : ℝ) :
    MeasurableSet (cut S i R) :=
  h.inter (measurableSet_le (show Measurable (fun x : I → ℝ => |x i|) by fun_prop) measurable_const)

omit [DecidableEq I] in
theorem inside (h : T = cut S i R) (hz : 0 < z) (hr : 0 ≤ R) (V : (I → ℝ) → ℝ) (x : I → ℝ) :
    S.indicator (weight z V) x ≤ T.indicator (weight z V) x +
      exp (-(R*R/z)) * (S.indicator (weight z V) x * exp (|x i| * R/z)) := by
  subst T
  have q : 0 ≤ S.indicator (weight z V) x :=
    Set.indicator_nonneg (fun y _ => (weight_pos z V y).le) x
  by_cases e : x ∈ S
  · by_cases b : |x i| ≤ R
    · rw [Set.indicator_of_mem (show x ∈ cut S i R from ⟨e,b⟩),Set.indicator_of_mem e]
      exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le
        (mul_nonneg (exp_pos _).le (exp_pos _).le))
    · rw [Set.indicator_of_notMem (show x ∉ cut S i R from fun w => b w.2),zero_add,
        mul_left_comm,← exp_add]
      apply le_mul_of_one_le_right q
      apply one_le_exp
      rw [add_comm,← sub_eq_add_neg,sub_nonneg]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_not_ge b) hr) hz.le
  · rw [Set.indicator_of_notMem e,Set.indicator_of_notMem
      (show x ∉ cut S i R from fun w => e w.1)]
    simp

theorem Free.retain (g : Free i S) (h : Potential L V) (hz : 0 < z) (hr : 0 ≤ R)
    (hl : 4*L*z ≤ R) :
    (1-loss z R) * (∫ x in S, weight z V x) ≤ ∫ x in cut S i R, weight z V x := by
  have p := h.integrable hz
  obtain ⟨m,n⟩ := g.exponential h hz hr
  have c := cut_measurable g.measurable i R
  have q := integral_mono (p.indicator g.measurable)
    ((p.indicator c).add (m.const_mul (exp (-(R*R/z))))) (inside rfl hz hr V)
  simp only [Pi.add_apply] at q
  rw [integral_add (p.indicator c) (m.const_mul _), integral_const_mul, integral_indicator c] at q
  have u := mul_le_mul_of_nonneg_left n (exp_pos (-(R*R/z))).le
  rw [← mul_assoc] at u
  have j := u.trans (mul_le_mul_of_nonneg_right (cost hz hr hl)
    (integral_nonneg (Set.indicator_nonneg (fun x _ => (weight_pos ..).le))))
  rw [← integral_indicator g.measurable]
  linarith only [q,j]

end KSVacuum.Perturbed
