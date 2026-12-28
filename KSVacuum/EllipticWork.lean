import KSVacuum.EllipticDivergence

/-!
# Polarization of the exact slab energy and the boundary work identity
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory

def speed (k : ℕ) (c t : ℝ) (Q U : Slice N) := fun a => slabVelocity k c t a Q U

/-- Twice the polarized integrand, with the test field in the conjugate slot. -/
def density (k : ℕ) (c t : ℝ) (Q' U' Q U : Slice N) :=
  (c:ℂ)⁻¹ * pair2 (speed k c t Q' U') (speed k c t Q U) +
    (c:ℂ) * ⟪magnetic k c t Q' U', magnetic k c t Q U⟫_ℂ

def slabPair (k : ℕ) (c : ℝ) (Q' U' Q U : Slice N) :=
  (1/2:ℂ) * ∫ t in (0:ℝ)..1, density k c t Q' U' Q U

def work (k : ℕ) (c t : ℝ) (Q' U' Q U : Slice N) :=
  pair2 (tangent (path k c t Q' U')) (speed k c t Q U)

theorem density_continuous (k : ℕ) (c : ℝ) (Q' U' Q U : Slice N) :
    Continuous (fun t => density k c t Q' U' Q U) := by
  unfold density pair2 speed
  exact (continuous_const.mul (((velocity_continuous ..).inner (𝕜 := ℂ) (velocity_continuous ..)).add
    ((velocity_continuous ..).inner (𝕜 := ℂ) (velocity_continuous ..)))).add
      (continuous_const.mul ((magnetic_continuous ..).inner (𝕜 := ℂ) (magnetic_continuous ..)))

theorem work_deriv (k : ℕ) (c t : ℝ) (Q' U' Q U : Slice N) :
    HasDerivAt (fun s => work k c s Q' U' Q U)
      (((c^2:ℝ):ℂ) * ⟪magnetic k c t Q' U', magnetic k c t Q U⟫_ℂ +
        pair2 (tangent (drift k c t Q' U')) (speed k c t Q U)) t := by
  have a (i : Fin 3) := (apply_deriv (component i N) (path_deriv k c t Q' U')).inner ℂ
    (slabVelocity_deriv k c t i Q U)
  rw [← path_curl k c t Q' U',← pair2_rotate,← pair2_right_smul]
  have w := (a 0).fun_add (a 1)
  simp only [work,pair2,tangent,speed]
  convert w using 1
  ring

theorem drift_pair (h : Divergence k c Q U) (Q' U' : Slice N) (t : ℝ) :
    pair2 (tangent (drift k c t Q' U')) (speed k c t Q U) =
      pair2 (speed k c t Q' U') (speed k c t Q U) -
        (c:ℂ)*⟪component 2 N Q'.field, component 2 N Q.force⟫_ℂ := by
  have e : tangent (drift k c t Q' U') = fun i =>
      speed k c t Q' U' i + difference k i N (component 2 N Q'.field) := by
    funext i
    exact eq_add_of_sub_eq (path_velocity ..)
  rw [e,pair2_left_add]
  unfold speed
  rw [gradient_velocity,h.work,neg_mul,sub_eq_add_neg]

theorem work_density (hc : 0 < c) (h : Divergence k c Q U) (Q' U' : Slice N) (t : ℝ) :
    HasDerivAt (fun s => work k c s Q' U' Q U)
      ((c:ℂ) * density k c t Q' U' Q U -
        (c:ℂ) * ⟪component 2 N Q'.field, component 2 N Q.force⟫_ℂ) t := by
  have e : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [density,mul_add,← mul_assoc,mul_inv_cancel₀ e,one_mul]
  convert work_deriv k c t Q' U' Q U using 1
  rw [drift_pair h,Complex.ofReal_pow]
  ring

theorem work_identity (hc : 0 < c) (h : Divergence k c Q U) (Q' U' : Slice N) :
    2*(c:ℂ) * slabPair k c Q' U' Q U =
      work k c 1 Q' U' Q U - work k c 0 Q' U' Q U +
      (c:ℂ) * ⟪component 2 N Q'.field, component 2 N Q.force⟫_ℂ := by
  have a : Continuous (fun t => (c:ℂ)*density k c t Q' U' Q U) :=
    continuous_const.mul (density_continuous k c Q' U' Q U)
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => work_density hc h Q' U' t)
    ((a.sub continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (a.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,one_smul] at d
  rw [slabPair,← d]
  ring

end KSVacuum.Uneven.Slab.Elliptic
