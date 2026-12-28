import KSVacuum.CompactTransfer

/-!
# Energy argument in §4.1

The weak Neumann identities are explicit inputs. This part works in
the real Hilbert space of square-integrable vector fields. The variables
u, F, G represent W∇v, W∇f and W⁻¹∇g respectively.
-/

noncomputable section
namespace KSVacuum.Cube
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A H : E →L[ℝ] E} {c ε : ℝ} {u F G : E}

def Coercive (H : E →L[ℝ] E) (c : ℝ) := ∀ x, c * ‖x‖^2 ≤ inner ℝ x (H x)

theorem perturb (h : Coercive H c) (he : ‖A-H‖ ≤ ε) : Coercive A (c-ε) := by
  intro x
  have e := norm_inner_le_norm (𝕜 := ℝ) x ((A-H) x)
  have f : -inner ℝ x ((A-H) x) ≤ ‖x‖ * (ε*‖x‖) := (neg_le_abs (inner ℝ x ((A-H) x))).trans (by
    rw [← Real.norm_eq_abs]
    exact e.trans (mul_le_mul_of_nonneg_left ((A-H).le_of_opNorm_le he x) (norm_nonneg _)))
  rw [sub_apply, inner_sub_right] at f
  linarith [h x]

theorem estimate (h : Coercive H c)
    (he : inner ℝ u (H u) ≤ inner ℝ u F) :
    c * ‖u‖ ≤ ‖F‖ := by
  rcases (norm_nonneg u).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact norm_nonneg _
  have k := (h u).trans (he.trans ((le_abs_self _).trans (abs_real_inner_le_norm u F)))
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem covariance {r z : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (h : Coercive H c)
    (he : inner ℝ u (H u) ≤ inner ℝ u F) (hz : z = r * inner ℝ u G) :
    |z| ≤ (r/c) * ‖F‖ * ‖G‖ := by
  have e := estimate h he
  rw [hz, abs_mul, abs_of_nonneg hr]
  calc
    _ ≤ r * (‖u‖ * ‖G‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hr
    _ ≤ r * (‖F‖/c * ‖G‖) := by
      have hu : ‖u‖ ≤ ‖F‖/c := (le_div_iff₀' hc).mpr e
      gcongr
    _ = _ := by ring

theorem weighted_covariance {r z D : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (h : Coercive H c) (ha : ‖A-H‖ ≤ c/2) (hd : 0 ≤ D)
    (hN : inner ℝ u F = r*D + inner ℝ u (A u))
    (hz : z = r * inner ℝ u G) :
    |z| ≤ (2*r/c) * ‖F‖ * ‖G‖ := by
  have e := covariance hr (by linarith : 0 < c-c/2) (perturb h ha)
    (show inner ℝ u (A u) ≤ inner ℝ u F by linarith [mul_nonneg hr hd]) hz
  rwa [show r/(c-c/2) = 2*r/c by field_simp; ring] at e

/-- No loss of two in the unweighted case. -/
theorem variance_bound {r z D : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (h : Coercive H c) (hd : 0 ≤ D)
    (hN : inner ℝ u F = r*D + inner ℝ u (H u))
    (hz : z = r * inner ℝ u F) (hF : ‖F‖ ≤ 1) :
    z ≤ r/c := by
  have e := covariance hr hc h
    (show inner ℝ u (H u) ≤ inner ℝ u F by linarith [mul_nonneg hr hd]) hz
  exact (le_abs_self _).trans (e.trans ((mul_le_of_le_one_right (by positivity) hF).trans
    (mul_le_of_le_one_right (by positivity) hF)))

end KSVacuum.Cube
