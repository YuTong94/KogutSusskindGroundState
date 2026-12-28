import KSVacuum.EllipticElastic

/-!
# Solving the magnetic jump equation, including zero spatial momentum
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}

theorem phase_sq (τ : ℝ) :
    conj (timePhase τ)*timePhase τ = ((2*(1-cos τ):ℝ):ℂ) := by
  change conj (wave τ - 1) * (wave τ - 1) = _
  rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat,wave_cos,map_sub,map_one]
  linear_combination wave_unit τ

theorem green_identity (hc : 0 < c) (hp : 0 ≤ p) (t : ℝ) :
    green c p * (c⁻¹*(2*(1-t)) + stiffness c p t*p^2) + reflect (c*p)*t = 1 := by
  rcases hp.eq_or_lt with rfl|hp
  · simp [green,reflect]
    field_simp
    ring
  have h := sinh_pos_iff.mpr (mul_pos hc hp)
  have u := cosh_pos (c*p)
  rw [green,ite_eq_right hp.ne',stiffness,ite_eq_right hp.ne',reflect]
  field_simp
  ring

theorem jump_mode (hc : 0 < c) (τ : ℝ) (q z : Triple) (h : q 2 = timePhase τ) :
    spatial q z =
      (green c (momentum q):ℂ) * spatial q (elastic c (cos τ) q z) +
      (reflect (c*momentum q):ℂ) * (cos τ:ℂ) * spatial q z := by
  have v := congrArg Complex.ofReal (green_identity hc (show 0 ≤ momentum q from sqrt_nonneg _) (cos τ))
  rw [force_curl,h,← mul_assoc,← add_mul]
  push_cast at v
  rw [mul_assoc (c:ℂ)⁻¹,phase_sq]
  push_cast
  rw [v,one_mul]

theorem harmonic_jump (hc : 0 < c) (τ : ℝ) (Y F : Fields N)
    (h : adjoint (A k (timePhase τ) c (cos τ) N) (A k (timePhase τ) c (cos τ) N Y) = F) :
    magneticCurl k N Y = traceGreen k N c (magneticCurl k N F) +
      (cos τ:ℂ) • radial k N (fun p => reflect (c*p)) (magneticCurl k N Y) := by
  apply (freq N).injective
  funext i j
  let q := symbol k (timePhase τ) i j
  have p : fineWave k i j = momentum q := rfl
  have r := elastic_freq hc ⟨neg_one_le_cos τ,cos_le_one τ⟩ k (timePhase τ) Y
  rw [h] at r
  have a : spatial q (coeffs N F i j) = spatial q (elastic c (cos τ) q (coeffs N Y i j)) := by
    rw [r]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,traceGreen,radial_freq,
    mag_freq (timePhase τ),p]
  change spatial q (coeffs N Y i j) = (green c (momentum q):ℂ) * spatial q (coeffs N F i j) +
    (cos τ:ℂ) * ((reflect (c*momentum q):ℂ)*spatial q (coeffs N Y i j))
  rw [a,mul_left_comm,← mul_assoc]
  exact jump_mode hc τ q _ rfl

end KSVacuum.Uneven.Slab.Elliptic
