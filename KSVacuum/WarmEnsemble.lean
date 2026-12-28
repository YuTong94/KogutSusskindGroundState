import KSVacuum.FlagReport
import KSVacuum.MeasurementEffect

/-!
# Warm states with arbitrary finite classical records

The vector is pure conditional on a complete record. Only *average*
ground weight is required. Discarding classical records is expressed by
the sum of their joint probabilities.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Measurement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {α : Type} [Fintype α] {x y v : E} {b ε : ℝ} {A : E →L[ℂ] E}

structure Ensemble (α E : Type) [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  law : Law α
  state : α → E
  unit : ∀ i, ‖state i‖ = 1
  flag : ℝ
  lower : 2/3 ≤ flag
  upper : flag ≤ 1

def weight (v x : E) := ‖⟪v,x⟫_ℂ‖^2

theorem overlap_le (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) : weight v x ≤ 1 := by
  apply pow_le_one₀ (norm_nonneg _)
  exact (norm_inner_le_norm v x).trans_eq (by rw [hv,hx,one_mul])

theorem projected (hv : ‖v‖ = 1) (x : E) :
    ‖Adiabatic.line v x‖^2 = weight v x := by
  rw [Adiabatic.line_apply,norm_smul,hv,mul_one]
  rfl

theorem projected_value (D : Effect E) (v x : E) :
    D.value (Adiabatic.line v x) = D.value v * weight v x := by
  rw [Adiabatic.line_apply,D.scale,mul_comm]
  rfl

theorem applied_error (hA : ‖A - Adiabatic.line v‖ ≤ b) (hx : ‖x‖ = 1) :
    ‖A x - Adiabatic.line v x‖ ≤ b :=
  ((A-Adiabatic.line v).le_opNorm x).trans (by rw [hx,mul_one]; exact hA)

theorem effect_estimate (D : Effect E) (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    (c : ‖A‖ ≤ 1) (hA : ‖A - Adiabatic.line v‖ ≤ b) :
    weight v x - 2*b ≤ ‖A x‖^2 ∧
    |D.value (A x) - D.value v * ‖A x‖^2| ≤ 4*b := by
  have h := applied_error hA hx
  have p := (apply_contract c x).trans_eq hx
  have q : ‖Adiabatic.line v x‖ ≤ 1 := by
    rw [Adiabatic.line_apply,norm_smul,hv,mul_one]
    exact (norm_inner_le_norm v x).trans_eq (by rw [hv,hx,one_mul])
  have l := mass_diff p q h
  rw [projected hv] at l
  have e := D.difference p q h
  rw [projected_value] at e
  have a := (D.range v).1
  have t := (D.range v).2.trans_eq (by rw [hv,one_pow])
  refine ⟨by linarith [(abs_le.mp l).1],?_⟩
  apply (abs_sub_le _ (D.value v * weight v x) _).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg a,abs_sub_comm (weight v x)]
  exact (add_le_add e ((mul_le_of_le_one_left (abs_nonneg _) t).trans l)).trans_eq (by ring)

namespace Ensemble
variable (w : Ensemble α E)

def overlap (v : E) := w.law.mean (fun i => weight v (w.state i))

theorem flag_nonneg : 0 ≤ w.flag := (by norm_num : (0:ℝ) ≤ 2/3).trans w.lower

def attempt (D : Effect E) (A : E →L[ℂ] E) (c : ‖A‖ ≤ 1) : Report where
  pass := w.flag * w.law.mean (fun i => ‖A (w.state i)‖^2)
  joint := w.flag * w.law.mean (fun i => D.value (A (w.state i)))
  nonneg := mul_nonneg w.flag_nonneg (w.law.le_mean (fun _ => (D.range _).1))
  valid := mul_le_mul_of_nonneg_left (w.law.mean_mono fun _ => (D.range _).2) w.flag_nonneg
  upper := by
    apply le_trans _ (mul_le_of_le_one_right w.flag_nonneg le_rfl |>.trans w.upper)
    exact mul_le_mul_of_nonneg_left (w.law.mean_le fun i =>
      pow_le_one₀ (norm_nonneg _) ((apply_contract c _).trans_eq (w.unit i))) w.flag_nonneg

end Ensemble
end KSVacuum.Measurement
