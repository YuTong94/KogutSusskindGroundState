import KSVacuum.TwoLevels

/-!
# Converting a Rayleigh bound to a vector estimate

The vector may be unnormalized, for example after applying a cutoff
or selecting a successful branch. The phase is exhibited explicitly.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖:ℂ)

@[simp] theorem phase_unit (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases h : z = 0
  · simp [h,phase]
  simp [phase,h,Complex.norm_real]

theorem phase_align (z : ℂ) : RCLike.re (conj (phase z) * z) = ‖z‖ := by
  by_cases h : z = 0
  · simp [h]
  have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  have he : conj (phase z) * z = (‖z‖:ℂ) := by
    rw [phase,ite_eq_right h,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
      mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    field_simp
  rw [he]
  exact Complex.ofReal_re _

def unitVector (v : H) := (‖v‖:ℂ)⁻¹ • v

theorem unitVector_unit {v : H} (hv : v ≠ 0) : ‖unitVector v‖ = 1 := by
  rw [unitVector,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem phase_distance {w v : H} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) :
    ‖phase ⟪w,v⟫_ℂ • w - v‖^2 = 2*(1 - ‖⟪w,v⟫_ℂ‖) := by
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_left,phase_align,norm_smul,phase_unit,hw,hv]
  ring

theorem phase_distance_le {w v : H} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) :
    ‖phase ⟪w,v⟫_ℂ • w - v‖^2 ≤ 2*(1 - ‖⟪w,v⟫_ℂ‖^2) := by
  rw [phase_distance hw hv]
  have h : ‖⟪w,v⟫_ℂ‖ ≤ 1 := by simpa [hw,hv] using norm_inner_le_norm w v
  nlinarith [norm_nonneg ⟪w,v⟫_ℂ]

theorem TwoLevels.fidelity {a b g ε : ℝ} (h : TwoLevels H a b)
    {v : H} (hv : v ≠ 0) (hl : g ≤ b-a)
    (he : h.form v ≤ (a+ε)*‖v‖^2) :
    g * (1 - ‖⟪h.ground,unitVector v⟫_ℂ‖^2) ≤ ε := by
  have en := pow_le_pow_left₀ (norm_nonneg _) (h.overlap v) 2
  have e : g*(‖v‖^2 - ‖⟪h.ground,v⟫_ℂ‖^2) ≤ ε*‖v‖^2 := by
    linarith [h.spectral v,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr en)]
  rw [unitVector,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_eq_div,div_pow]
  have hp := norm_pos_iff.mpr hv
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ‖v‖^2)
  rwa [mul_assoc,sub_mul,div_mul_cancel₀ _ (by positivity),one_mul]

theorem TwoLevels.approx {a b g ε : ℝ} (h : TwoLevels H a b)
    {v : H} (hv : v ≠ 0) (hg : 0 < g) (hl : g ≤ b-a)
    (he : h.form v ≤ (a+ε)*‖v‖^2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • h.ground - unitVector v‖^2 ≤ 2*ε/g := by
  refine ⟨_,phase_unit _,(phase_distance_le h.unit (unitVector_unit hv)).trans ?_⟩
  rw [le_div_iff₀ hg]
  linarith [h.fidelity hv hl he]

end KSVacuum
