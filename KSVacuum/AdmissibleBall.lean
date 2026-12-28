import KSVacuum.LowerTests

/-!
# Simultaneous retained tests at every slice
-/

noncomputable section
open scoped Quaternion
open Real
namespace KSVacuum.Weak
open Coordinates

variable {m N L M : ℕ} {hm : 1 < m} {x b : ℝ} {ι : Type*} [Fintype ι]

structure Fits (m : ℕ) (x : ℝ) : Prop where
  ge : 1 ≤ R x
  space : (m:ℝ)^2 * R x^4 * x^(1/200:ℝ) ≤ 1
  face : (2*Real.pi*m) * R x^2 * x^(1/200:ℝ) ≤ 1

theorem fits (m : ℕ) : small (Fits m) := by
  apply ((log_large 1).and ((eventual_decay (by norm_num : (0:ℝ) < 1/200)
    ((m:ℝ)^2) 4 zero_lt_one).and (eventual_decay (by norm_num : (0:ℝ) < 1/200)
      (2*Real.pi*m) 2 zero_lt_one))).mono
  exact fun _ _ _ h => ⟨by simpa using h.1,h.2.1,h.2.2⟩

theorem fits_bounds (g : GridAt m hm N x b L) (hx : 0 < x) (hf : Fits m x) :
    (L:ℝ)^2*x^ρ ≤ x^η ∧ Real.pi*(2*x^ρ) ≤ b^η := by
  have e : x^ρ = x^(1/200:ℝ) * x^η := by
    rw [← rpow_add hx]
    norm_num [η,ρ]
  have h₁ : (L:ℝ)^2 ≤ (m:ℝ)^2 * R x^4 :=
    (pow_le_pow_left₀ (by positivity) g.count.le 2).trans_eq (by ring)
  have h₂ : 1 ≤ m * R x^2 := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hm.le) (one_le_pow₀ hf.ge)
  have hb := g.cut.pos
  have h₃ : x^η ≤ b^η * (m * R x^2) := by
    have j : x ≤ b * (m * R x^2) := by rw [← mul_assoc]; exact g.lower.le
    apply (rpow_le_rpow hx.le j eta_pos.le).trans
    rw [mul_rpow hb.le (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((rpow_le_rpow_of_exponent_le h₂ (by norm_num [η] : η ≤ 1)).trans_eq (rpow_one _))
      (by positivity)
  rw [e]
  constructor
  · rw [← mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans hf.space
  · linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity :
      0 ≤ 2*Real.pi*x^(1/200:ℝ)),mul_le_mul_of_nonneg_right hf.face
        (by positivity : 0 ≤ b^η)]

structure Retained (hl : 0 < L) (r : Plan L M) (τ : ι → ι) (w : ι → ℍ)
    (b x : ℝ) (z : Coordinates.Space hl ι) : Prop where
  spatial : ∀ j v, roundDistance (plaquette (expLinks (Coordinates.spatial hl z j) 1) v) ≤ b^η
  mixed : ∀ j v i, roundDistance (mixedFace (expLinks (Coordinates.spatial hl z j) 1)
    (expLinks (Coordinates.spatial hl z (τ j)) 1) (timeExp (temporal hl z j) (w j)) v i) ≤ b^η
  winding : ∀ j i,
    ‖r.period Smoothing.profile (expLinks (Coordinates.spatial hl z j) 1) i - 1‖ ≤ x^η

theorem retained_ball (g : GridAt m hm N x b L) (hl : 0 < L) (hx : 0 < x) (hf : Fits m x)
    {r : Plan L M} (hr : r.Large) (τ : ι → ι) (w : ι → ℍ) (hw : ∀ j, ‖w j‖ = 1)
    {z : Coordinates.Space hl ι} (hz : z ∈ Metric.ball 0 (x^ρ)) : Retained hl r τ w b x z := by
  obtain ⟨e,f⟩ := fits_bounds g hx hf
  have h : ‖z‖ ≤ x^ρ := (show ‖z‖ < x^ρ by simpa using hz).le
  have hs (j : ι) (v : Site) (i : Axis) := (spatial_bound hl z j v i).trans h
  have ht (j : ι) (v : Site) := (temporal_bound hl z j v).trans h
  have ht' (j : ι) (v : Site) : (temporal hl z j v).re = 0 := by
    unfold temporal rootFill
    split <;> rfl
  exact ⟨fun j v => (small_face (spatial_angular hl z j) (hs j) v).trans f,
    fun j v i => (small_mixed (spatial_angular hl z j) (spatial_angular hl z (τ j)) (ht' j)
      (hw j) (hs j) (hs (τ j)) (ht j) v i).trans f,
    fun j i => (small_winding r hr hl (spatial_angular hl z j) (hs j) i).trans e⟩

end KSVacuum.Weak
