import KSVacuum.NeumannTilt

/-!
# A signed boundary term for displacements from any point of a box
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

namespace Box
variable (B : Box I) (i : I)

theorem outward {f g : Fn I} (d : Slope i f g)
    (lo : ∀ x, x i = B.lo i → f x ≤ 0) (hi : ∀ x, x i = B.hi i → 0 ≤ f x) :
    0 ≤ B.J g := by
  rw [B.slices i]
  apply integral_nonneg
  intro y
  let x := (split i).symm (0,y)
  change (0 : ℝ) ≤ ∫ t in B.lo i..B.hi i, g (Function.update x i t)
  have hc : Continuous (fun t => g (Function.update x i t)) :=
    g.continuous.comp ((continuous_update (A := fun _ => ℝ) i).comp
      ((continuous_const (y := x)).prodMk (continuous_id' (X := ℝ))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d x t)
    (hc.intervalIntegrable _ _)]
  exact sub_nonneg.mpr ((lo _ (Function.update_self ..)).trans (hi _ (Function.update_self ..)))

end Box

def delta (m : I → ℝ) (i : I) := coord i - m i • (1 : Fn I)

omit [DecidableEq I] [Fintype I] in
@[simp] theorem delta_apply (m : I → ℝ) (i : I) (x : I → ℝ) :
    delta m i x = x i - m i := by simp [delta]

variable {B : Box I} {r : ℝ} {m : I → ℝ}

theorem displacement (P : Potential I) (hm : m ∈ B.carrier) (hr : 0 < r) (i : I) :
    B.avg (r⁻¹ • P.U) (delta m i * P.A i) ≤ r := by
  let U := r⁻¹ • P.U
  have d : Slope i (delta m i) 1 := by
    simpa [delta] using (Slope.coordinate i).sub ((Slope.one i).smul (m i))
  have e := B.outward i (d.mul ((P.dU i).smul r⁻¹).weight) (by
    intro x hx
    rw [mul_apply, delta_apply, hx]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm.1 i)) (exp_pos _).le) (by
    intro x hx
    rw [mul_apply, delta_apply, hx]
    exact mul_nonneg (sub_nonneg.mpr (hm.2 i)) (exp_pos _).le)
  have k : 1 * boltz U + delta m i * (boltz U * -(r⁻¹ • P.A i)) =
      boltz U * 1 - r⁻¹ • (boltz U * (delta m i * P.A i)) := by
    ext x
    simp only [mul_apply, add_apply, neg_apply, smul_apply, smul_eq_mul, sub_apply, one_apply]
    ring
  rw [k, map_sub, map_smul, smul_eq_mul] at e
  have q : r⁻¹ * B.W U (delta m i * P.A i) ≤ B.W U 1 := sub_nonneg.mp e
  rw [Box.avg_apply, div_le_iff₀ (B.partition_pos _)]
  exact (inv_mul_le_iff₀ hr).mp q

end KSVacuum.Neumann
