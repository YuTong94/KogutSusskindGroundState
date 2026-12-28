import KSVacuum.PhysicalHeat
import KSVacuum.CutDoubling

/-!
# Mixed form expansion on the real subspace
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} (p : Problem N m)

theorem polarize_series {v a b : ℕ → ℝ} {A B M : ℝ}
    (ha : HasSum (fun k => v k * (a k)^2) A)
    (hb : HasSum (fun k => v k * (b k)^2) B)
    (hs : HasSum (fun k => v k * (a k + b k)^2) (A + 2*M + B)) :
    HasSum (fun k => v k * (a k * b k)) M := by
  have e := ((hs.sub ha).sub hb).mul_left (1/2)
  rw [show 1/2 * (A + 2*M + B - A - B) = M by ring] at e
  apply e.congr_fun
  intro k
  ring

namespace Problem
variable {v w : p.State}

def coeff (v : p.State) (i : ℕ) : ℝ := (⟪p.vector i,v⟫_ℂ).re

theorem coeff_real (hv : IsReal v) (i : ℕ) :
    ⟪p.vector i,v⟫_ℂ = (p.coeff v i : ℂ) := by
  unfold coeff
  change ⟪(p.vector i).val,v.val⟫_ℂ = ((⟪(p.vector i).val,v.val⟫_ℂ).re:ℂ)
  rw [← hv.recover,p.basis_coefficient,Complex.ofReal_re]

theorem mixed_norm (hv : IsReal v) (hw : IsReal w) :
    HasSum (fun k => 1 * (p.coeff v k * p.coeff w k)) (⟪v,w⟫_ℂ).re := by
  apply polarize_series (A := ‖v‖^2) (B := ‖w‖^2)
  · exact (p.parseval v).congr_fun fun i => by
      rw [p.coeff_real hv,Complex.norm_real,Real.norm_eq_abs,sq_abs,one_mul]
  · exact (p.parseval w).congr_fun fun i => by
      rw [p.coeff_real hw,Complex.norm_real,Real.norm_eq_abs,sq_abs,one_mul]
  · have u : ‖v+w‖^2 = ‖v‖^2 + 2*(⟪v,w⟫_ℂ).re + ‖w‖^2 := norm_add_sq (𝕜 := ℂ) _ _
    rw [← u]
    exact (p.parseval (v+w)).congr_fun fun i => by
      rw [inner_add_right,p.coeff_real hv,p.coeff_real hw,← Complex.ofReal_add,
        Complex.norm_real,Real.norm_eq_abs,sq_abs,one_mul]

theorem form_sum (v w : p.State) :
    p.Q (v+w) = p.Q v + 2*(pair p.hm p.x p.u v w).re + p.Q w := by
  have e := congrArg Complex.re (pair_diag p.hm p.x p.u (v+w))
  rw [pair_sum,pair_add,pair_add,pair_diag,pair_diag,← pair_flip _ _ _ v w] at e
  simp only [Complex.add_re,Complex.conj_re,Complex.ofReal_re] at e
  unfold Q
  linarith

theorem mixed_form (hv : IsReal v) (hw : IsReal w) :
    HasSum (fun k => p.level k * (p.coeff v k * p.coeff w k))
      (pair p.hm p.x p.u v w).re := by
  apply polarize_series (A := p.Q v) (B := p.Q w)
  · exact (p.expansion v).congr_fun fun i => by
      rw [p.coeff_real hv,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · exact (p.expansion w).congr_fun fun i => by
      rw [p.coeff_real hw,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · rw [← p.form_sum]
    exact (p.expansion (v+w)).congr_fun fun i => by
      rw [inner_add_right,p.coeff_real hv,p.coeff_real hw,← Complex.ofReal_add,
        Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Problem
end KSVacuum.Physical
