import KSVacuum.PWHeatProjection

/-!
# The real action of the finite kernel on arbitrary square-integrable inputs
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Tensor Poly Filter Topology
variable {N m n : ℕ}

def heatField (n : ℕ) (f : RealSpace N) : Functions N := ∑ i : Multi N n,
  ((eigenWeight i:ℂ)*⟪wave N (Tensor.psi i),includeReal N f⟫_ℂ) • Tensor.psi i

theorem field_test (n : ℕ) (f g : RealSpace N) :
    freeTest n f g = ⟪includeReal N g,wave N (heatField n f)⟫_ℂ := by
  simp only [freeTest,heatField,map_sum,map_smul,inner_sum,inner_smul_right]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem weighted_wave (v : Functions N) (f : RealSpace N) :
    (fun U => conj (v U) * (f U:ℂ)) =ᵐ[law N]
     (fun U => ⟪wave N v U,includeReal N f U⟫_ℂ) := by
  filter_upwards [wave_value v,real_value f] with U a b
  rw [a,b,RCLike.inner_apply,mul_comm]

theorem weighted_integrable (v : Functions N) (f : RealSpace N) :
    Integrable (fun U => conj (v U) * (f U:ℂ)) (law N) :=
  (L2.integrable_inner (𝕜 := ℂ) (wave N v) (includeReal N f)).congr (weighted_wave v f).symm

theorem weighted_inner (v : Functions N) (f : RealSpace N) :
    (∫ U, conj (v U) * (f U:ℂ) ∂law N) = ⟪wave N v,includeReal N f⟫_ℂ := by
  rw [L2.inner_def]
  exact integral_congr_ae (weighted_wave v f)

theorem field_value (n : ℕ) (f : RealSpace N) (U : Config N) :
    heatField n f U = ((∫ V, partialKernel n U V * f V ∂law N : ℝ):ℂ) := by
  rw [← integral_complex_ofReal,heatField,sum_apply]
  simp_rw [Complex.ofReal_mul,lattice_sum n,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ =>
    ((weighted_integrable (Tensor.psi i) f).const_mul _).const_mul _)]
  simp only [integral_const_mul,weighted_inner,smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  ring

def haarMass (f : RealSpace N) : ℝ := ∫ U, f U ∂law N

theorem sandwich_mass {v : Config N → ℝ} {f : RealSpace N} {a b : ℝ}
    (hf : 0 ≤ f) (hv : Integrable (fun U => v U * f U) (law N))
    (h : ∀ U, v U ∈ Set.Icc a b) :
    (∫ U, v U * f U ∂law N : ℝ) ∈ Set.Icc (a * haarMass f) (b * haarMass f) := by
  have e := (Lp.memLp f).integrable (by norm_num)
  have k := (Lp.coeFn_nonneg f).mpr hf
  rw [haarMass,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono_ae (e.const_mul a) hv (k.mono fun U r =>
    mul_le_mul_of_nonneg_right (h U).1 r),
    integral_mono_ae hv (e.const_mul b) (k.mono fun U r =>
    mul_le_mul_of_nonneg_right (h U).2 r)⟩

theorem field_bounds (n : ℕ) {f : RealSpace N} (hf : 0 ≤ f) (U : Config N) :
    (heatField n f U).re ∈ Set.Icc ((1/2:ℝ)^(2*N^2)*haarMass f) (2^(2*N^2)*haarMass f) := by
  rw [field_value,Complex.ofReal_re]
  refine sandwich_mass hf ?_ (partial_bounds n U)
  have k : Continuous (partialKernel n U) :=
    (kernel_cont n N).comp (f := fun V : Config N => (U,V))
      ((continuous_const (y:=U)).prodMk continuous_id)
  refine ((Lp.memLp f).integrable (by norm_num)).bdd_mul (c := 2^(2*N^2))
    k.aestronglyMeasurable (Filter.Eventually.of_forall fun V => ?_)
  rw [Real.norm_of_nonneg ((show (0:ℝ) ≤ (1/2)^(2*N^2) by positivity).trans
    (partial_bounds n U V).1)]
  exact (partial_bounds n U V).2

theorem test_bounds (n : ℕ) {f g : RealSpace N} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (freeTest n f g).re ∈ Set.Icc ((1/2:ℝ)^(2*N^2)*haarMass f*haarMass g)
      (2^(2*N^2)*haarMass f*haarMass g) := by
  have h : (fun U => (heatField n f U).re * g U) =ᵐ[law N]
      (fun U => (⟪includeReal N g U,wave N (heatField n f) U⟫_ℂ).re) := by
    filter_upwards [real_value g,wave_value (heatField n f)] with U a b
    rw [a,b,RCLike.inner_apply,Complex.conj_ofReal,Complex.re_mul_ofReal]
  rw [field_test,real_integral_pair,← integral_congr_ae h]
  exact sandwich_mass hg
    ((L2.integrable_inner (𝕜 := ℂ) (includeReal N g) (wave N (heatField n f))).re.congr h.symm)
    (field_bounds n hf)

end KSVacuum.Physical.PW
