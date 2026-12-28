import KSVacuum.NeumannLocality

/-!
# From a score bound on a box to a normalized log-density ratio
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

variable {B : Box I} {f : Fn I} {df : I → Fn I} {L D : ℝ}

/-- The coordinate widths may differ. Only their sum is charged. -/
theorem oscillation (d : ∀ i, Slope i f (df i))
    (b : ∀ i x, x ∈ B.carrier → |df i x| ≤ L)
    (hl : 0 ≤ L) {x y : I → ℝ} (hx : x ∈ B.carrier) (hy : y ∈ B.carrier) :
    |f y - f x| ≤ L * ∑ i, (B.hi i - B.lo i) := by
  have e := Cube.segment (f := fun t => f (x+t • (y-x))) (D := L*∑ i, (B.hi i-B.lo i))
    (fun t _ => directional d x (y-x) t) (by
      intro t ht
      have z : x + t • (y-x) ∈ B.carrier :=
        (convex_Icc B.lo B.hi).add_smul_sub_mem hx hy ht
      apply (abs_sum_le_sum_abs ..).trans
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, Pi.sub_apply]
      exact mul_le_mul (b i _ z)
        (abs_sub_le_iff.mpr ⟨by linarith [hy.2 i,hx.1 i],by linarith [hy.1 i,hx.2 i]⟩)
        (abs_nonneg _) hl)
  simpa using e

namespace Box
omit [DecidableEq I]

theorem log_lower {u v : Fn I} (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    (iu : B.J u = 1) (iv : B.J v = 1) {x : I → ℝ}
    (h : ∀ y ∈ B.carrier, log (u y) - log (v y) ≤ log (u x) - log (v x) + D) :
    -D ≤ log (u x) - log (v x) := by
  let C := log (u x) - log (v x) + D
  have e : B.J u ≤ B.J (exp C • v) := by
    apply B.mono
    intro y hy
    rw [smul_apply, smul_eq_mul, ← log_le_log_iff (hu y) (mul_pos (exp_pos _) (hv y)),
      log_mul (exp_pos _).ne' (hv y).ne', log_exp]
    exact sub_le_iff_le_add.mp (h y hy)
  rw [iu, map_smul, smul_eq_mul, iv, mul_one, one_le_exp_iff] at e
  unfold C at e
  linarith

theorem log_absolute {u v : Fn I} (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    (iu : B.J u = 1) (iv : B.J v = 1) (x : I → ℝ)
    (h : ∀ y ∈ B.carrier, |log (u y) - log (v y) - (log (u x) - log (v x))| ≤ D) :
    |log (u x) - log (v x)| ≤ D := by
  apply abs_le.mpr
  constructor
  · exact log_lower hu hv iu iv fun y hy => by linarith [(abs_le.mp (h y hy)).2]
  · have e := log_lower hv hu iv iu (D := D) (x := x)
      (fun y hy => by linarith [(abs_le.mp (h y hy)).1])
    linarith

omit [Fintype I] in
theorem nonempty (B : Box I) : B.lo ∈ B.carrier := ⟨le_rfl,fun i => (B.lt i).le⟩

end Box

end KSVacuum.Neumann
