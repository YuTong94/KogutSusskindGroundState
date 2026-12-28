import KSVacuum.Fidelity

/-!
# Pure-state trace distance and uniqueness up to phase
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {a b g ε : ℝ} {v w : H}

/-- The pure-state formula, used on unit vectors. -/
def pureDistance (v w : H) := Real.sqrt (1 - ‖⟪v,w⟫_ℂ‖^2)

theorem pureDistance_nonneg (v w : H) : 0 ≤ pureDistance v w := Real.sqrt_nonneg _

theorem pureDistance_le_norm (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    pureDistance v w ≤ ‖v-w‖ := by
  rw [pureDistance,Real.sqrt_le_iff,norm_sub_sq (𝕜 := ℂ),hv,hw]
  refine ⟨norm_nonneg _,?_⟩
  have h : RCLike.re ⟪v,w⟫_ℂ ≤ ‖⟪v,w⟫_ℂ‖ := Complex.re_le_norm _
  nlinarith [sq_nonneg (1-‖⟪v,w⟫_ℂ‖)]

theorem pureDistance_phase (v w : H) {z : ℂ} (hz : ‖z‖ = 1) :
    pureDistance (z • v) w = pureDistance v w := by
  rw [pureDistance,pureDistance,inner_smul_left,norm_mul,RCLike.norm_conj,hz,one_mul]

theorem TwoLevels.pure_bound (h : TwoLevels H a b) (hw : ‖w‖ = 1)
    (hg : 0 < g) (hl : g ≤ b-a) (he : 0 ≤ ε) (hw' : h.form w ≤ a + g*ε^2) :
    pureDistance h.ground w ≤ ε := by
  have k := h.spectral w
  rw [hw,one_pow,mul_one] at k
  have l := h.overlap w
  rw [hw] at l
  have p : 0 ≤ 1 - ‖⟪h.ground,w⟫_ℂ‖^2 := by nlinarith [norm_nonneg ⟪h.ground,w⟫_ℂ]
  rw [pureDistance,Real.sqrt_le_iff]
  exact ⟨he,le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hl p).trans
    (by linarith only [hw',k])) hg⟩

theorem TwoLevels.simple (h : TwoLevels H a b) (hg : a < b) (hw : ‖w‖ = 1) (he : h.form w = a) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z • h.ground = w := by
  obtain ⟨z,hz,k⟩ := h.approx (norm_ne_zero_iff.mp (by rw [hw]; norm_num))
    (sub_pos.mpr hg) le_rfl (ε := 0) (by rw [hw,one_pow,mul_one,he,add_zero])
  simp only [unitVector,hw,Complex.ofReal_one,inv_one,one_smul,mul_zero,zero_div] at k
  exact ⟨z,hz,sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))⟩

end KSVacuum
