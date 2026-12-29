import KSVacuum.VarianceCompact
import KSVacuum.GaussianParts
import KSVacuum.MonomialIntegral

/-!
# Integrability and single-coordinate integration by parts at fixed variance
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def density (z : ℝ) (x : I → ℝ) := weight z (fun _ => 0) x
def integral (z : ℝ) (f : (I → ℝ) → ℝ) := ∫ x, f x * density z x

theorem density_pos (z : ℝ) (x : I → ℝ) : 0 < density z x := weight_pos ..

theorem density_cont (z : ℝ) : Continuous (density (I := I) z) := by
  unfold density weight
  fun_prop

theorem density_int (I : Type) [Fintype I] (hz : 0 < z) :
    Integrable (density (I := I) z) := (zeroPotential I).integrable hz

theorem bounded_int (hz : 0 < z) (a : Continuous f) (b : ∀ x, |f x| ≤ D) :
    Integrable (fun x => f x * density z x) := by
  apply ((density_int I hz).const_mul D).mono' (a.mul (density_cont z)).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (density_pos z x)]
  exact mul_le_mul_of_nonneg_right (b x) (density_pos z x).le

theorem coord_int (hz : 0 < z) (hu : z ≤ 1) (i : I) :
    Integrable (fun x => |x i| * density z x) := by
  have a := (zeroPotential I).mono_abs (Set.left_mem_Icc.mpr zero_le_one) hz hu
    ({i} : Finset I) id
  unfold evaluated at a
  simpa [mono,density] using a

theorem product_int (hz : 0 < z) (hu : z ≤ 1) (i : I)
    (a : Continuous f) (b : ∀ x, |f x| ≤ D) :
    Integrable (fun x => x i * f x * density z x) := by
  apply ((coord_int hz hu i).const_mul D).mono'
    (((continuous_apply i).mul a).mul (density_cont z)).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (density_pos z x),← mul_assoc,mul_comm D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b x) (abs_nonneg _))
    (density_pos z x).le

end KSVacuum.Perturbed.Variance
