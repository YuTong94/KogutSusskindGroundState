import KSVacuum.HaarKernel

/-!
# Exact composition of the nonnegative heat densities at two different times
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar
set_option maxHeartbeats 180000

variable {N m : ℕ} (p : Problem N m) {x u r t : ℝ}

namespace Problem
open Transfer.Expansion
variable (ht : 0 < t) {s : ℝ}

theorem kernel_add (hs : 0 < s) :
    liftOp (p.heatOp hs) (p.kernel ht) = p.kernel (add_pos ht hs) := by
  have h := (liftOp (p.heatOp hs)).hasSum (p.heatExpansion ht 0).row_sum
  apply h.unique
  apply (p.heatExpansion (add_pos ht hs) 0).row_sum.congr_fun
  intro i
  rw [map_smul,p.heat_decay,p.heat_decay]
  symm
  change decay p.level (t+s) i • square (p.basisReal i) =
    decay p.level t i • liftOp (p.heatOp hs) (square (p.basisReal i))
  have k : liftOp (p.heatOp hs) (square (p.basisReal i)) =
      decay p.level s i • square (p.basisReal i) := by
    apply Lp.ext
    filter_upwards [lift_value (p.heatOp hs) (square (p.basisReal i)),
      square_ae (p.basisReal i),Lp.coeFn_smul (decay p.level s i)
        (square (p.basisReal i))] with U a b c
    rw [a,c,Pi.smul_apply,b,map_smul,p.heat_mode,smul_comm]
  rw [k,smul_smul,decay,decay,decay,← exp_add,
    show -t*p.level i + -s*p.level i = -(t+s)*p.level i by ring]


def heatFactor (ht : 0 < t) (U V : Config N) := ENNReal.ofReal (p.density ht U V)

theorem heatFactor_meas : Measurable (fun z : Config N × Config N => p.heatFactor ht z.1 z.2) :=
  (p.density_measurable ht).ennreal_ofReal

theorem heatFactor_add (hs : 0 < s) :
    ∀ᵐ U ∂law N, ∀ᵐ V ∂law N, p.heatFactor (add_pos ht hs) U V =
      ∫⁻ Z, p.heatFactor ht U Z * p.heatFactor hs Z V ∂law N := by
  have e := lift_value (p.heatOp hs) (p.kernel ht)
  rw [p.kernel_add ht hs] at e
  filter_upwards [p.density_agrees (add_pos ht hs),p.density_agrees ht,e] with U b h k
  filter_upwards [b,p.density_agrees hs,(p.heatExpansion hs 0).action (p.kernel ht U)]
    with V w y a
  have j : p.density (add_pos ht hs) U V = ⟪p.kernel hs V,p.kernel ht U⟫_ℝ :=
    w.trans ((congrArg (fun v : RealSpace N => v V) k).trans a)
  have m : 0 ≤ᵐ[law N] (fun Z => ⟪p.kernel hs V Z,p.kernel ht U Z⟫_ℝ) := by
    filter_upwards [h,y] with Z d f
    change 0 ≤ ⟪p.kernel hs V Z,p.kernel ht U Z⟫_ℝ
    rw [Real.inner_apply,← d,← f]
    exact mul_nonneg (p.density_range hs V Z).1 (p.density_range ht U Z).1
  rw [heatFactor,j,L2.inner_def,ofReal_integral_eq_lintegral_ofReal
    (L2.integrable_inner (𝕜 := ℝ) (p.kernel hs V) (p.kernel ht U)) m]
  apply lintegral_congr_ae
  filter_upwards [h,y] with Z d f
  rw [Real.inner_apply,← d,← f,mul_comm (p.density hs V Z),ENNReal.ofReal_mul (p.density_range ht U Z).1,
    heatFactor,heatFactor,p.density_symm hs V Z]

end Problem
end KSVacuum.Physical
