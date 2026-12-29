import KSVacuum.MicroLocalTrack

/-!
# Uniform bound for the tangent to the complex characteristic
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

theorem Box.track_velocity (b : Box r k x) (h : Level k) (s : Small r)
    (t : I) : ‖trackSpeed r x t‖ ≤ 2 := by
  rw [trackSpeed_apply,Prod.norm_def,Prod.norm_def,norm_zero]
  have a := b.admissible h s
  refine max_le zero_le_two (max_le ?_ ?_)
  · exact ((motion r x).norm_coe_le_norm _).trans
      ((motion_bound s a).le.trans (s.unit.trans (by norm_num)))
  change ‖(2*((t:ℝ):ℂ)) • x.2.2‖ ≤ 2
  rw [norm_smul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_right (by have := t.2.1; positivity)
    (a.2.2.le.trans (pow_le_one₀ s.pos.le s.unit))).trans
      (mul_le_of_le_one_right zero_le_two t.2.2)

end KSVacuum.Physical.MicroEuler.Locality
