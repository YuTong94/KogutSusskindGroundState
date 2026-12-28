import KSVacuum.TrotterTrace

/-!
# A jointly measurable heat kernel including its diagonal

The value at a pair is determined using the scalar product of two
half-time rows. The nonnegative representative agrees almost
everywhere with the spectral kernel and is symmetric everywhere.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

open InnerProductSpace Transfer.Expansion

theorem kernel_double :
    liftOp (p.heatOp (half_pos ht)) (p.kernel (half_pos ht)) = p.kernel ht := by
  have h := (liftOp (p.heatOp (half_pos ht))).hasSum (p.heatExpansion (half_pos ht) 0).row_sum
  apply h.unique
  apply (p.heatExpansion ht 0).row_sum.congr_fun
  intro i
  rw [map_smul,p.heat_decay,p.heat_decay]
  symm
  change decay p.level t i • square (p.basisReal i) =
    decay p.level (t/2) i • liftOp (p.heatOp (half_pos ht)) (square (p.basisReal i))
  have k : liftOp (p.heatOp (half_pos ht)) (square (p.basisReal i)) =
      decay p.level (t/2) i • square (p.basisReal i) := by
    apply Lp.ext
    filter_upwards [lift_value (p.heatOp (half_pos ht)) (square (p.basisReal i)),
      square_ae (p.basisReal i),Lp.coeFn_smul (decay p.level (t/2) i)
        (square (p.basisReal i))] with U a b c
    rw [a,c,Pi.smul_apply,b,map_smul,p.heat_mode,smul_comm]
  rw [k,smul_smul,decay,decay,← exp_add,
    show -(t/2)*p.level i + -(t/2)*p.level i = -t*p.level i by ring]

def densityRoot (ht : 0 < t) (U : Config N) := ‖p.kernel (half_pos ht) U‖

def density (ht : 0 < t) (U V : Config N) :=
  max 0 ⟪p.kernel (half_pos ht) U,p.kernel (half_pos ht) V⟫_ℝ

theorem density_measurable : Measurable fun z : Config N × Config N => p.density ht z.1 z.2 := by
  have m := Lp.stronglyMeasurable (p.kernel (half_pos ht))
  exact measurable_const.max
    ((m.comp_measurable measurable_fst).inner (𝕜 := ℝ) (m.comp_measurable measurable_snd)).measurable

theorem density_range (U V : Config N) :
    p.density ht U V ∈ Set.Icc 0 (p.densityRoot ht U * p.densityRoot ht V) :=
  ⟨le_max_left _ _,max_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm _ _))⟩

theorem density_symm (U V : Config N) : p.density ht U V = p.density ht V U := by
  rw [density,density,real_inner_comm]

theorem density_diag (U : Config N) : p.density ht U U = (p.densityRoot ht U)^2 := by
  rw [density,real_inner_self_eq_norm_sq,max_eq_right (sq_nonneg _)]
  rfl

theorem density_agrees :
    ∀ᵐ U ∂law N, ∀ᵐ V ∂law N, p.density ht U V = p.kernel ht U V := by
  have h := lift_value (p.heatOp (half_pos ht)) (p.kernel (half_pos ht))
  rw [p.kernel_double ht] at h
  filter_upwards [h,p.kernel_pos ht] with U e u
  have k := (p.heatExpansion (half_pos ht) 0).action (p.kernel (half_pos ht) U)
  filter_upwards [k,u] with V b c
  have d : p.kernel ht U V = ⟪p.kernel (half_pos ht) V,p.kernel (half_pos ht) U⟫_ℝ :=
    (congrArg (fun v : RealSpace N => v V) e).trans b
  rw [density,real_inner_comm,← d,max_eq_right c]

theorem density_integrable :
    Integrable (fun U => p.densityRoot ht U ^ 2) (law N) :=
  (Lp.memLp _).integrable_norm_pow (by norm_num)

end Problem
end KSVacuum.Physical
