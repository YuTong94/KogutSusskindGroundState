import KSVacuum.RegularUpperPressureTrace
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Matrix.PosDef

/-!
# Antitonicity of positive finite traces per transfer step
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Matrix
namespace MicroSlice
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

theorem trace_power (h : A.IsHermitian) (M : ℕ) :
    (A ^ M).trace = ∑ i, h.eigenvalues i ^ M := by
  conv_lhs =>
    rw [h.spectral_theorem,← map_pow,Unitary.conjStarAlgAut_apply,trace_mul_cycle,
      Unitary.coe_star_mul_self,one_mul,diagonal_pow,trace_diagonal]
  simp

theorem trace_root_anti (h : A.PosSemidef) {m n : ℕ} (p : 0 < m) (d : m ≤ n) :
    (A ^ n).trace ^ (1/(n:ℝ)) ≤ (A ^ m).trace ^ (1/(m:ℝ)) := by
  rw [trace_power h.isHermitian,trace_power h.isHermitian]
  simpa only [rpow_natCast] using Real.rpow_sum_rpow_le univ
    (f := h.isHermitian.eigenvalues) (fun i _ => h.eigenvalues_nonneg i)
    (show 0 < (m:ℝ) by exact_mod_cast p) (show (m:ℝ) ≤ n by exact_mod_cast d)

theorem root_log {x y m n : ℝ} (p : 0 < x) (q : 0 < y)
    (e : y ^ (1/n) ≤ x ^ (1/m)) : log y / n ≤ log x / m := by
  have h := log_le_log (rpow_pos_of_pos q _) e
  rw [log_rpow q,log_rpow p] at h
  simpa only [one_div,inv_mul_eq_div] using h

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
