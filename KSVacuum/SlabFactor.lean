import KSVacuum.SpectralDifference

/-!
# A linear factor of the slab energy, with the correct normalization per mode
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero N]

def response (c t : ℝ) (q : Triple) : Triple →ₗ[ℂ] Triple where
  toFun z := ![(√(c⁻¹):ℝ) * timeX q z, (√(c⁻¹):ℝ) * timeY q z,
    (√(stiffness c (momentum q) t):ℝ) * spatial q z]
  map_add' z w := by
    funext i
    fin_cases i <;> simp [timeX,timeY,spatial] <;> ring
  map_smul' a z := by
    funext i
    fin_cases i <;> simp [timeX,timeY,spatial] <;> ring

theorem response_size (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (q z : Triple) :
    square (response c t q z) = form c t q z := by
  have a := (stiffness_pos hc (show 0 ≤ momentum q by unfold momentum; positivity) ht).le
  change ‖((√(c⁻¹):ℝ):ℂ)* timeX q z‖^2 + ‖((√(c⁻¹):ℝ):ℂ)* timeY q z‖^2 +
    ‖((√(stiffness c (momentum q) t):ℝ):ℂ) * spatial q z‖^2 = _
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    Real.sq_sqrt a,Real.sq_sqrt (inv_nonneg.mpr hc.le),form,electric,magnetic,mul_add]

def factor (k : ℕ) (D : ℂ) (c t : ℝ) (N : ℕ) [NeZero N] :
    Channels N →ₗ[ℂ] Channels N where
  toFun u := (modes N).symm fun i j => response c t (symbol k D i j) (modes N u i j)
  map_add' u v := by
    rw [← map_add]
    apply congrArg (modes N).symm
    funext i j
    simp only [modes_add,map_add,Pi.add_apply]
  map_smul' a u := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg (modes N).symm
    funext i j
    simp only [map_smul,Pi.smul_apply]

theorem modes_factor (k : ℕ) (D : ℂ) (c t : ℝ) (u : Channels N) :
    modes N (factor k D c t N u) =
      fun i j => response c t (symbol k D i j) (modes N u i j) :=
  LinearEquiv.apply_symm_apply _ _

theorem factor_gradient (k : ℕ) (D : ℂ) (c t : ℝ) (u : CPlane N) :
    factor k D c t N (gradient k D u) = 0 := by
  have z (q : Triple) : response c t q q = 0 := by
    funext i
    fin_cases i <;> simp [response,timeX,timeY,spatial,mul_comm]
  apply (modes N).injective
  rw [modes_factor,map_zero]
  funext i j
  simp only [modes_gradient,map_smul,z,smul_zero,Pi.zero_apply]

theorem factor_sum (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (k : ℕ) (D : ℂ)
    (u : Channels N) :
    ∑ i, ∑ j, form c t (symbol k D i j) (modes N u i j) =
      (N:ℝ)^2 * volume (factor k D c t N u) := by
  rw [← modes_size,modes_factor]
  simp only [response_size hc ht]

theorem energy_upper (hc : 0 < c) (ht : t ∈ Set.Icc (-1:ℝ) 1) (k : ℕ) (D : ℂ)
    (u : Channels N) :
    volume (factor k D c t N u) ≤ scale c * (variation k u + ‖D‖^2 * volume u) := by
  have hn := NeZero.pos N
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^2 by positivity)
  rw [← factor_sum hc ht,mul_left_comm _ (scale c),← modes_total,mul_sum]
  exact sum_le_sum fun _ _ => by rw [mul_sum]; exact sum_le_sum fun _ _ => upper hc ht _ _

end KSVacuum.Uneven.Slab
