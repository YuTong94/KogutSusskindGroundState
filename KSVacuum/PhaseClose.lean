import KSVacuum.AdiabaticVector

/-!
# Vector estimates modulo a global phase

Unnormalized inputs are allowed. This is useful for branches carrying
an initialization flag and for comparing different spectral choices.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {v w u : E} {a b : ℝ}

def PhaseClose (v w : E) (a : ℝ) := ∃ c : ℂ, ‖c‖ = 1 ∧ ‖c • v-w‖ ≤ a

namespace PhaseClose

theorem of_norm (h : ‖v-w‖ ≤ a) : PhaseClose v w a :=
  ⟨1,norm_one,by simpa only [one_smul] using h⟩

theorem of_pure (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : pureDistance v w ≤ a) :
    PhaseClose v w (2*a) := Adiabatic.phase_bound hv hw h

theorem mono (h : PhaseClose v w a) (hab : a ≤ b) : PhaseClose v w b := by
  obtain ⟨c,hc,l⟩ := h
  exact ⟨c,hc,l.trans hab⟩

theorem symm (h : PhaseClose v w a) : PhaseClose w v a := by
  obtain ⟨c,hc,l⟩ := h
  have p : c ≠ 0 := norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero)
  refine ⟨c⁻¹,by rw [norm_inv,hc,inv_one],?_⟩
  rw [← one_mul ‖c⁻¹ • w-v‖,← hc,← norm_smul,smul_sub,smul_inv_smul₀ p,norm_sub_rev]
  exact l

theorem trans (h : PhaseClose v w a) (k : PhaseClose w u b) : PhaseClose v u (a+b) := by
  obtain ⟨c,hc,l⟩ := h
  obtain ⟨d,hd,r⟩ := k
  refine ⟨d*c,by rw [norm_mul,hd,hc,one_mul],?_⟩
  rw [mul_smul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (d • w) _).trans
  rw [← smul_sub,norm_smul,hd,one_mul]
  exact add_le_add l r

theorem map (h : PhaseClose v w a) (U : E →ₗᵢ[ℂ] F) : PhaseClose (U v) (U w) a := by
  obtain ⟨c,hc,l⟩ := h
  exact ⟨c,hc,by rw [← map_smul,← map_sub,U.norm_map]; exact l⟩

theorem reflect {U : E →ₗᵢ[ℂ] F} (h : PhaseClose (U v) (U w) a) : PhaseClose v w a := by
  obtain ⟨c,hc,l⟩ := h
  rw [← map_smul,← map_sub,U.norm_map] at l
  exact ⟨c,hc,l⟩

theorem pure (h : PhaseClose v w a) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    pureDistance v w ≤ a := by
  obtain ⟨c,hc,l⟩ := h
  rw [← pureDistance_phase _ _ hc]
  exact (pureDistance_le_norm (by rw [norm_smul,hc,hv,one_mul]) hw).trans l

end PhaseClose

theorem unitVector_phase {c : ℂ} (hc : ‖c‖ = 1) (w : E) :
    unitVector (c • w) = c • unitVector w := by
  rw [unitVector,unitVector,norm_smul,hc,one_mul,smul_comm]

theorem pureDistance_phase_right (v w : E) {c : ℂ} (hc : ‖c‖ = 1) :
    pureDistance v (c • w) = pureDistance v w := by
  rw [pureDistance,pureDistance,inner_smul_right,norm_mul,hc,one_mul]

end KSVacuum
