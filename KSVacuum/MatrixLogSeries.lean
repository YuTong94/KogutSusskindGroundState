import KSVacuum.FourierMatrix

/-!
# The trace polynomial for the actual logarithm of a positive determinant
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R S : ℝ → Matrix I I ℂ} {A : Matrix I I ℂ}
open Matrix _root_.Unitary

theorem spectral_pow (h : A.IsHermitian) (n : ℕ) :
    (A^n).trace = ∑ i, (h.eigenvalues i : ℂ)^n := by
  conv_lhs =>
    rw [h.spectral_theorem,← map_pow,conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,
      one_mul,diagonal_pow,trace_diagonal]
  rfl

theorem spectral_det (h : A.IsHermitian) :
    (1-A).det = ∏ i, (1-(h.eigenvalues i:ℂ)) := by
  conv_lhs =>
    rw [h.spectral_theorem,conjStarAlgAut_apply,det_one_sub_mul_comm,← Matrix.mul_assoc,
      coe_star_mul_self,one_mul,← diagonal_one,diagonal_sub,det_diagonal]
  rfl

theorem spectral_log (h : A.IsHermitian) (l : ∀ i, |h.eigenvalues i| < 1) :
    log ‖(1-A).det‖ = ∑ i, log (1-h.eigenvalues i) := by
  have p (i : I) : 0 < 1-h.eigenvalues i :=
    sub_pos.mpr ((le_abs_self _).trans_lt (l i))
  rw [spectral_det h,norm_prod]
  have e (i : I) : ‖1-(h.eigenvalues i:ℂ)‖ = 1-h.eigenvalues i := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (p i)]
  simp_rw [e]
  exact Real.log_prod (fun i _ => (p i).ne')

def polynomial (n : ℕ) (A : Matrix I I ℂ) :=
  ∑ j ∈ range n, (A^(j+1)).trace / ((j:ℂ)+1)

theorem approx (h : A.IsHermitian) (l : ∀ i, |h.eigenvalues i| ≤ a)
    (ha : a < 1) (n : ℕ) :
    ‖polynomial n A + (log ‖(1-A).det‖ : ℂ)‖ ≤ Fintype.card I * (a^(n+1)/(1-a)) := by
  have e (i : I) := (l i).trans_lt ha
  rw [spectral_log h e,polynomial]
  simp only [spectral_pow h,Finset.sum_div,Complex.ofReal_sum]
  rw [sum_comm,← sum_add_distrib]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b:=∑ _ : I, a^(n+1)/(1-a)) _ (by simp)
  refine sum_le_sum fun i _ => ?_
  have q := Real.abs_log_sub_add_sum_range_le (e i) n
  have b : |h.eigenvalues i|^(n+1) / (1-|h.eigenvalues i|) ≤ a^(n+1)/(1-a) := by
    have p : 0 < 1-a := by linarith
    have : 0 ≤ a := (abs_nonneg _).trans (l i)
    gcongr <;> exact l i
  have w := q.trans b
  rw [← Real.norm_eq_abs,← Complex.norm_real] at w
  push_cast at w
  exact w

end KSVacuum.CircleLog
